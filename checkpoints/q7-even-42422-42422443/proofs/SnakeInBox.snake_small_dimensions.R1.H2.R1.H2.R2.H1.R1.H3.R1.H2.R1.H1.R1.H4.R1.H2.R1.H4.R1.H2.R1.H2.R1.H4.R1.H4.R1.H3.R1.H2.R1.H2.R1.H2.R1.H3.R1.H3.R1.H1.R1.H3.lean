import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s34324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 8559955857719852957704) (lf 57349)) (node (lf 10805813393) (lf 1008926176385433690) (lf 945864778902454308) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 7084387486198430908456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 1044912086343999500) (lf 15906676933) (lf 15906676933))) (node (node (lf 79174032212100) (lf 3227973) (lf 9002956938666584981512) (lf 79174032212100)) (node (lf 128104447402121) (lf 819734305072136208) (lf 990893079265738800) (lf 128104447402121)) (node (lf 16175079569) (lf 6863008546213539004462) (lf 16175079569) (lf 16175079569)) (node (lf 15906726061) (lf 122610311200804) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035244966473436872716) (lf 3277173) (lf 9002893890470824935436) (lf 10035244966473436872716)) (node (lf 1466419) (lf 138550008840216) (lf 9003002001051137835064) (lf 1466419)) (node (lf 65426781003847) (lf 8043708263219759530048) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434676557187077582389332) (lf 134153237332016) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12550643867) (lf 878304193193394216) (lf 7748515297854340235284) (lf 12550643867)) (node (lf 1531963) (lf 954857689472204828) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 1135039055815180400) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245789) (lf 1004418178912763974) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1335431) (lf 3440927) (lf 7231871349203642138632) (lf 1335431)) (node (lf 10773348921001831055364) (lf 864770297587499024) (lf 1062977062656868388) (lf 10773348921001831055364)) (node (lf 12175256455500754599946) (lf 8855446054063609479208) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15503777959) (lf 81370236289044) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3359055) (lf 8707529812508821061644) (lf 11476885643)) (node (lf 102815948431499) (lf 954842293893496848) (lf 1098986069003108400) (lf 102815948431499)) (node (lf 133605361361107) (lf 954858786567913518) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449927727) (lf 1004410480183771174) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 3408255) (lf 747678904554389524) (lf 10134659219)) (node (lf 16443187379) (lf 100063611633688) (lf 1044956066809086012) (lf 16443187379)) (node (lf 991319) (lf 9298167925027583557696) (lf 991319) (lf 991319)) (node (lf 8121147447) (lf 891817741928415288) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569877) (lf 131952939393136) (lf 8707809040083765051412) (lf 51131384569877)) (node (lf 1423172670715281436) (lf 8264961085922410414108) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1827035) (lf 860285394489851912) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 1044957722653294666) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 7231925392399170682888) (lf 4630683653)) (node (lf 100617059360903) (lf 8855139796094808195088) (lf 990883183661121574) (lf 100617059360903)) (node (lf 14832722061) (lf 1080963977670688822) (lf 14832722061) (lf 14832722061)) (node (lf 131957033582760) (lf 1044940126843371540) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 95118293082253) (lf 3293533) (lf 8117315066942334484492) (lf 95118293082253)) (node (lf 129753983303820) (lf 837755296490422296) (lf 882803388063383602) (lf 129753983303820)) (node (lf 64327135158341) (lf 864791192066850870) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132323242088) (lf 1004410480452206634) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182981046450943836164) (lf 11544059928) (lf 8560036929110215540756) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 963883575726948376) (lf 8560280149878373056580) (lf 93696104730989123407757334)) (node (lf 67626206978123) (lf 8855419053356566134862) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121032761) (lf 120959097602108) (lf 8121032761) (lf 8121032761))) (node (node (lf 270351) (lf 927848738104918074) (lf 990885382684229668) (lf 270351)) (node (lf 35737953509409) (lf 9298086840443081441308) (lf 35737953509409) (lf 35737953509409)) (node (lf 106994141370981130044981282) (lf 1044909887320743944) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 1098993770618060882) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355786375) (lf 3522871) (lf 1098953083654209544) (lf 13355786375)) (node (lf 31338833174537) (lf 954857688666898448) (lf 7453367404769078444074) (lf 31338833174537)) (node (lf 12322920488879339946054) (lf 981901278542774356) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846250155) (lf 105015708942372) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3211625) (lf 7748461250260765179916) (lf 9731956875)) (node (lf 1071961176664227982) (lf 981877083783626776) (lf 8707746009480191049784) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 864793391090106426) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896947) (lf 107764957872176) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159239) (lf 138551552344088) (lf 828743699323617300) (lf 12282159239)) (node (lf 35737953558553) (lf 123153356161048) (lf 8707809069770579001418) (lf 35737953558553)) (node (lf 68725718605853) (lf 1080980466855444564) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 990899676537126980) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237135) (lf 963883583041880142) (lf 909828284765110308) (lf 1237135)) (node (lf 1663171) (lf 9298239962830412316700) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 860285394758287372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 5460866824533992112136) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548869) (lf 3227925) (lf 74770012209160) (lf 548869)) (node (lf 15100813457) (lf 123158389522528) (lf 1098987168514752548) (lf 15100813457)) (node (lf 860231) (lf 8265006128515753967656) (lf 860231) (lf 860231)) (node (lf 7047274567) (lf 1098983321835044876) (lf 7047274567) (lf 7047274567))) (node (node (lf 92368641532036) (lf 3162439) (lf 9003056017858387312648) (lf 92368641532036)) (node (lf 127554691580040) (lf 7822284257551779889168) (lf 107756703416368) (lf 127554691580040)) (node (lf 63228026200147) (lf 837765196256067630) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104396091565) (lf 129755190755364) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731940489) (lf 3449251) (lf 9002902897670079692812) (lf 9731940489)) (node (lf 11289920813158002606098) (lf 954858784151683096) (lf 909834881834975292) (lf 11289920813158002606098)) (node (lf 1108007568553951430) (lf 8043735284817523802176) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13724936101522781798484) (lf 882810542271004722) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12550627467) (lf 1080971124227833896) (lf 9002893894868871446548) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 94568469954588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980386013) (lf 127556167467103) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 1044943978019749958) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3277089) (lf 7305676339897124077576) (lf 1335443)) (node (lf 30239724216359) (lf 981863889643962384) (lf 828753594659766310) (lf 30239724216359)) (node (lf 14698537163) (lf 9298239969427482083368) (lf 14698537163) (lf 14698537163)) (node (lf 7047258153) (lf 1004410478975811604) (lf 7047258153) (lf 7047258153))) (node (node (lf 15944059559941) (lf 3162451) (lf 828739301008506892) (lf 15944059559941)) (node (lf 129205167055019) (lf 8265123208911926280208) (lf 1044946171204288560) (lf 129205167055019)) (node (lf 8043744303020015894674) (lf 981880384332185646) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194319) (lf 990896932522786854) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 107215269134371) (lf 882786895388770324) (lf 12013723795)) (node (lf 16376070322) (lf 1080966172666970136) (lf 1099005860212703292) (lf 16376070322)) (node (lf 8120967253) (lf 7896161339924160348238) (lf 8120967253) (lf 8120967253)) (node (lf 16577880279) (lf 1044940129259290680) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280076) (lf 878307492130979886) (lf 9003001981259928535060) (lf 85837127663781805736280076)) (node (lf 1423205656265465884) (lf 7822257242551085383708) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 6510321697) (lf 882780300131205128) (lf 6510321697) (lf 6510321697)) (node (lf 2105535) (lf 1098989367538040895) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221568645) (lf 3326251) (lf 7305739390291907379208) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 6420223621556246741008) (lf 8560199068592405823526) (lf 8486322024707362447522)) (node (lf 1613965) (lf 1008908582655885370) (lf 1613965) (lf 1613965)) (node (lf 7315742763) (lf 1062954525352886292) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246853) (lf 3408225) (lf 76969840869388) (lf 10537246853)) (node (lf 26941189349391) (lf 963856087935844376) (lf 882806686598266936) (lf 26941189349391)) (node (lf 7852499029) (lf 8265069186607118663734) (lf 7852499029) (lf 7852499029)) (node (lf 13577380161132188991536) (lf 909832139498405930) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 14295408787) (lf 107214866432024) (lf 765693304540315668) (lf 14295408787)) (node (lf 135802102669491) (lf 1135020364117164056) (lf 9003056050843736145988) (lf 135802102669491)) (node (lf 138003542139091) (lf 9298167932724164952142) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 129749620613180) (lf 8389615707) (lf 8389615707))) (node (node (lf 188431) (lf 107214866939962) (lf 4026925092) (lf 188431)) (node (lf 106115624272032) (lf 9298113862040845713436) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876163) (lf 1098983321566609416) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 1044957723861254236) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 8117450172732132589576) (lf 13355901063)) (node (lf 26940786647049) (lf 1135001673762045968) (lf 8560181056392919564330) (lf 26940786647049)) (node (lf 16040714439) (lf 1135023665873649748) (lf 16040714439) (lf 16040714439)) (node (lf 68727060930667) (lf 107758515421220) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706443) (lf 3260781) (lf 9002839847275296391180) (lf 13892706443)) (node (lf 62125695688745) (lf 1134999473395925016) (lf 8560181064089500958776) (lf 62125695688745)) (node (lf 121510330671253) (lf 9298086856935755857978) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846332147) (lf 122608834625584) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 878304192388087836) (lf 8117396136133673811988) (lf 31337759285257)) (node (lf 66524279136281) (lf 138546787581976) (lf 8707854110164899299410) (lf 66524279136281)) (node (lf 68725718556701) (lf 8855446079352376918102) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732019261) (lf 1044957722250641476) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1318945) (lf 1080977173353726030) (lf 1062950674377408548) (lf 1318945)) (node (lf 11953940565910645915652) (lf 864785697729937448) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 882810539720867852) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 630578718649188360) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277083) (lf 891787497707962376) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1135039060579942512) (lf 1062960569982205988) (lf 319523)) (node (lf 565257) (lf 8043708250025619996712) (lf 565257) (lf 565257)) (node (lf 16040927463) (lf 122605478903828) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 3342663) (lf 6789068428839538032652) (lf 5033271307)) (node (lf 1400875) (lf 864770301345923088) (lf 129749620326448) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 8855301942174068244526) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 15906676909) (lf 134148203995172) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 3375485) (lf 9002920912068589207564) (lf 1543675923)) (node (lf 16308953267) (lf 95665565057048) (lf 1062957271447273532) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 8265105220901695832128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662549) (lf 1004413779524010034) (lf 16443662549) (lf 16443662549))) (node (node (lf 1286173) (lf 107214867365946) (lf 8707754996888236507156) (lf 1286173)) (node (lf 855786745484361882) (lf 7822203199355556839452) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832803997) (lf 666607518017028104) (lf 14832803997) (lf 14832803997)) (node (lf 1139548161054703836) (lf 1098987173548294214) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 872488965) (lf 3260709) (lf 828737101985349640) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 1134986279256260624) (lf 1062940778772693030) (lf 88859811120685952419553314)) (node (lf 8634058124478159274122) (lf 864786797510000686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121032745) (lf 909808493555867668) (lf 8121032745) (lf 8121032745))) (node (node (lf 1206980094371930122) (lf 3359067) (lf 945832893064970252) (lf 1206980094371930122)) (node (lf 8633859947400709554314) (lf 9298167898639304491024) (lf 1098993765584617520) (lf 8633859947400709554314)) (node (lf 1744981) (lf 9298239972726016966702) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 1062940778773078054) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 107212047581200) (lf 990873288056274964) (lf 14161436819)) (node (lf 1499191) (lf 954868679756480536) (lf 8707755023276515573828) (lf 1499191)) (node (lf 8120868889) (lf 954876378753957966) (lf 8120868889) (lf 8120868889)) (node (lf 16577650871) (lf 107758515421244) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682645) (lf 878304194132918326) (lf 828753594659684388) (lf 121506840682645)) (node (lf 516151) (lf 7600923335263932383260) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 909801897895477256) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 990907373118521426) (lf 2023663) (lf 2023663)))) (node (node (node (lf 882786900221427845) (lf 3244337) (lf 8707691939896383438856) (lf 882786900221427845)) (node (lf 1384489) (lf 8855193839290336739344) (lf 9003001991155533185062) (lf 1384489)) (node (lf 15906611397) (lf 954868685662224448) (lf 15906611397) (lf 15906611397)) (node (lf 109412288176133265261412394) (lf 105014500835364) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1171471) (lf 3514795) (lf 990868890009862156) (lf 1171471)) (node (lf 61026049810471) (lf 1134992876326060056) (lf 990893079265771576) (lf 61026049810471)) (node (lf 7852433429) (lf 981884782378696758) (lf 7852433429) (lf 7852433429)) (node (lf 16175177961) (lf 990885382885965866) (lf 16175177961) (lf 16175177961))) (node (node (lf 14295408773) (lf 117658683621400) (lf 81367887380500) (lf 14295408773)) (node (lf 135801968418983) (lf 116556286296088) (lf 8707809067571555745862) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 8855401042256591503444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 1004411581708681284) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319063) (lf 954870336271843392) (lf 115454224236580) (lf 1319063)) (node (lf 1153027620231119008) (lf 8265123215508996046876) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892547) (lf 105012755988492) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 1098999268176199772) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 22541666230281) (lf 3375425) (lf 8117459179931387346952) (lf 22541666230281)) (node (lf 57727112224777) (lf 7822203192758487072784) (lf 8707773023381373927466) (lf 57727112224777)) (node (lf 1974479) (lf 1080983768879988826) (lf 1974479) (lf 1974479)) (node (lf 1639378441600868458) (lf 122608834625572) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 945832893065166860) (lf 7600842263877932630150)) (node (lf 35737416572945) (lf 105564659515416) (lf 8117477220718175928376) (lf 35737416572945)) (node (lf 990909030104334484) (lf 981886981401952314) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880243) (lf 122609640030256) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410057) (lf 981891931620196380) (lf 882786895388966932) (lf 3825410057)) (node (lf 66524279021593) (lf 7600815248872875294748) (lf 9003074078436385194076) (lf 66524279021593)) (node (lf 12839492374438441811996) (lf 8855446081551400173658) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727329366077) (lf 1098986074036666436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509830173) (lf 1008922871206674467) (lf 120952453562404) (lf 6509830173)) (node (lf 5839118407) (lf 1135001675372658728) (lf 5839118407) (lf 5839118407)) (node (lf 7315693605) (lf 1004411577950584844) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 666607514057605128) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1098953083654012936) (lf 1335429)) (node (lf 1400995) (lf 94567663861776) (lf 1098993765584617508) (lf 1400995)) (node (lf 1663051) (lf 8265096200508301541416) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 122605479002132) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3244363) (lf 7453151215494289850380) (lf 10403029131)) (node (lf 10994736881380117200906) (lf 8043708236831480463376) (lf 945863679390810160) (lf 10994736881380117200906)) (node (lf 102158438020456222074355730) (lf 8855364992568851546158) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211051) (lf 860288695038050342) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422773267) (lf 3506557) (lf 8560280119092047478796) (lf 3422773267)) (node (lf 133602945163411) (lf 927841584031383576) (lf 1062958370958917692) (lf 133602945163411)) (node (lf 5839167513) (lf 981890279936835648) (lf 5839167513) (lf 5839167513)) (node (lf 16443547861) (lf 105015708975160) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537319477269) (lf 117659288232022) (lf 8560199058696801173524) (lf 33537319477269)) (node (lf 35738222026781) (lf 9297942725255005323292) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 860278797419986952) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 990902975072010314) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 990866690986606600) (lf 1409392645)) (node (lf 96218610196615) (lf 7084252365015470014480) (lf 8117396146029278461990) (lf 96218610196615)) (node (lf 1663117) (lf 95669055324206) (lf 1663117) (lf 1663117)) (node (lf 131957033582820) (lf 945837291984273428) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95118293049483) (lf 3539291) (lf 1098955282677268492) (lf 95118293049483)) (node (lf 11611226252) (lf 756690501989793816) (lf 1062977062656868400) (lf 11611226252)) (node (lf 5704933397) (lf 7600923349557583544374) (lf 5704933397) (lf 5704933397)) (node (lf 1974385) (lf 860288695306485802) (lf 1974385) (lf 1974385))) (node (node (lf 10182728842672787832836) (lf 1080971122617221136) (lf 6789149498030877360148) (lf 10182728842672787832836)) (node (lf 65424767508503) (lf 1080969471201902616) (lf 8707773037675025088580) (lf 65424767508503)) (node (lf 991257) (lf 8855401038958056620110) (lf 991257) (lf 991257)) (node (lf 70926621122617) (lf 111063492804668) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 990879889489084564) (lf 1080971125167358006) (lf 990883183660941348) (lf 990879889489084564)) (node (lf 1564855) (lf 864776898415689756) (lf 1564855) (lf 1564855)) (node (lf 827459) (lf 1004418174752014344) (lf 827459) (lf 827459)) (node (lf 9445859000902036996286) (lf 1044957723190165586) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4765048839) (lf 3309875) (lf 909801896486076424) (lf 4765048839)) (node (lf 57727112241189) (lf 819749699845537808) (lf 7231952432688632627242) (lf 57727112241189)) (node (lf 1062970471896088716) (lf 105564659974208) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726059) (lf 6375735332) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723147) (lf 3228003) (lf 828739301277106188) (lf 5301723147)) (node (lf 131403384971431) (lf 837761893560287256) (lf 7453367412465659838520) (lf 131403384971431)) (node (lf 64327135043605) (lf 7600923351756606799930) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255348851) (lf 1098983323848310826) (lf 8255348851) (lf 8255348851))) (node (node (lf 5838675991) (lf 131954482479128) (lf 990873288056373268) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 1008926169741606936) (lf 8707908146763358076998) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 9298140914424935563348) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 945863686705791044) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269911) (lf 1080971125838446656) (lf 134148203610148) (lf 1269911)) (node (lf 614467) (lf 8855446047466539712540) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1004393985764278284) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 1099005865245966440) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 79790579942186610048679940) (lf 3506497) (lf 8560199052099731406856) (lf 79790579942186610048679940)) (node (lf 57728185999369) (lf 783705508053106704) (lf 882806686598234160) (lf 57728185999369)) (node (lf 16174932113) (lf 1135030262943416416) (lf 16174932113) (lf 16174932113)) (node (lf 16175177963) (lf 115461539381284) (lf 16175177963) (lf 16175177963))) (node (node (lf 26939175837705) (lf 3506545) (lf 1098955282677465100) (lf 26939175837705)) (node (lf 11215908654132681310224) (lf 119858310889496) (lf 8707809059874974351416) (lf 11215908654132681310224)) (node (lf 1098999269653250196) (lf 9298239979323086733370) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9224480056519836713138) (lf 127556167467056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6107389979) (lf 107212853674012) (lf 990873288056471572) (lf 6107389979)) (node (lf 12416639145) (lf 9297915703657241051164) (lf 12416639145) (lf 12416639145)) (node (lf 123709890977949) (lf 1135026961187274842) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419772) (lf 909835982755938374) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4362346513) (lf 1080981565829988387) (lf 1044942872669356068) (lf 4362346513)) (node (lf 1035945575865442498) (lf 8855220874082240544808) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906709733) (lf 945832893937762316) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 7231790284410349322248) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 8707529810309797806088) (lf 90117)) (node (lf 12953329821) (lf 1135026965952036954) (lf 990900775847247908) (lf 12953329821)) (node (lf 581701) (lf 837761897721184296) (lf 581701) (lf 581701)) (node (lf 16443547845) (lf 1044957718492545036) (lf 16443547845) (lf 16443547845))) (node (node (lf 756683911430455428) (lf 3260741) (lf 8560280116893024223240) (lf 756683911430455428)) (node (lf 128105521160329) (lf 7084387473004291375120) (lf 1044936275599491120) (lf 128105521160329)) (node (lf 131956429406352) (lf 7084369475098456277038) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175177957) (lf 127556167467044) (lf 16175177957) (lf 16175177957))) (node (node (lf 10035244966473436872712) (lf 3309941) (lf 8117459182130410602508) (lf 10035244966473436872712)) (node (lf 32439284424723) (lf 819750793317302296) (lf 9003056044246666379320) (lf 32439284424723)) (node (lf 47834326425623) (lf 8265069192104676802624) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250681444) (lf 134148203995184) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14698127515) (lf 927848736896958504) (lf 8117450179329202356244) (lf 14698127515)) (node (lf 33539064487979) (lf 981879287236476956) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305045) (lf 105012756471820) (lf 15101305045) (lf 15101305045)) (node (lf 141304224719085) (lf 990900782491205702) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597575) (lf 3473695) (lf 8117315064743311228936) (lf 1597575)) (node (lf 10773348921001831055364) (lf 927820693310210064) (lf 1099005860212703268) (lf 10773348921001831055364)) (node (lf 12175328513094792527882) (lf 1008898683561574440) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076870068535266164902) (lf 122605479100436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3457359) (lf 9002677717688710758412) (lf 13624500363)) (node (lf 129205167038635) (lf 9298113855443775946768) (lf 990900775847247920) (lf 129205167038635)) (node (lf 120410819158163) (lf 8265105211006091182126) (lf 120410819158163) (lf 120410819158163)) (node (lf 7449731119) (lf 909832139229970470) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 3473791) (lf 81367081975828) (lf 10403094675)) (node (lf 16443138197) (lf 1135007169977434136) (lf 1062970465587003452) (lf 16443138197)) (node (lf 712729) (lf 1080969471739166784) (lf 712729) (lf 712729)) (node (lf 7986896951) (lf 909828286174543928) (lf 7986896951) (lf 7986896951))) (node (node (lf 51131384569869) (lf 131954482970736) (lf 9002956945263654748180) (lf 51131384569869)) (node (lf 1423205656265465914) (lf 819740902141902876) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1827031) (lf 860288693024784392) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 1062960575552520266) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630814725) (lf 3195179) (lf 7305712368694143107080) (lf 4630814725)) (node (lf 127005875364007) (lf 702640714760290320) (lf 1044926379994873894) (lf 127005875364007)) (node (lf 15906463885) (lf 100067101835318) (lf 15906463885) (lf 15906463885)) (node (lf 131957033566376) (lf 1044916484390510612) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 10537279629) (lf 3342685) (lf 8560036924712169029644) (lf 10537279629)) (node (lf 15839109260) (lf 864776894657298456) (lf 7305793456577180106802) (lf 15839109260)) (node (lf 46734814781461) (lf 9298023804341949300790) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510992432) (lf 891817740988891178) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182981046451145187332) (lf 13087637528) (lf 8707610881700160389140) (lf 10182981046451145187332)) (node (lf 93696104730988573316399126) (lf 981897974504865816) (lf 8707854102468317904964) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961242) (lf 981897976518230094) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943288) (lf 120952655151164) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 778273) (lf 981891933633462330) (lf 1044928579017981988) (lf 778273)) (node (lf 96718788228421268288241696) (lf 8043735265026314502172) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 1044957718224109576) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 1099000918718709842) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 7305793433487435923464) (lf 11208351879)) (node (lf 57728185999399) (lf 1008900884195442704) (lf 8560172049193664806954) (lf 57728185999399)) (node (lf 12322920488879339945998) (lf 1008922876307046484) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15772246187) (lf 12818284580) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3506539) (lf 8117396131735627300876) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 1008898681950502936) (lf 9002893914660080746552) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 9298023806540972556346) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255332403) (lf 107758515421232) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429642887) (lf 878294296783290396) (lf 7231952420594004721684) (lf 14429642887)) (node (lf 66524816023607) (lf 1135030259721961496) (lf 9002956974950468698186) (lf 66524816023607)) (node (lf 68725987057749) (lf 9298239993616737894484) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 1004423676336767044) (lf 2072701) (lf 2072701))) (node (node (lf 1564823) (lf 981897981551394894) (lf 945857082320945188) (lf 1564823)) (node (lf 1728707) (lf 1134992876326813724) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 860288693293219852) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 630578717038575624) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 828737101985251336) (lf 90119)) (node (lf 15101075617) (lf 1135030264486920288) (lf 945866977925742628) (lf 15101075617)) (node (lf 581641) (lf 8855301938875533361192) (lf 581641) (lf 581641)) (node (lf 7047274535) (lf 1098955282677751820) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3211591) (lf 9003074032256896827400) (lf 1138699)) (node (lf 1044936279962468488) (lf 7896071233846752313360) (lf 108856349261872) (lf 1044936279962468488)) (node (lf 63228026216531) (lf 7822284274044454305838) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175177901) (lf 129749620613156) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715081) (lf 3506553) (lf 7748542315054057996300) (lf 10805715081)) (node (lf 11289920815357025861650) (lf 963865983540641816) (lf 945863679390810172) (lf 11289920815357025861650)) (node (lf 999917328870719638) (lf 8855392024062220468288) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13724936103172250566740) (lf 882803389875388466) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14698111115) (lf 107213658980392) (lf 7453376399873705295892) (lf 14698111115)) (node (lf 102816351084699) (lf 1135001674567352348) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 860264503768612872) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606975724) (lf 1044957722384859206) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597587) (lf 3178789) (lf 7453250292487068925960) (lf 1597587)) (node (lf 30239724199943) (lf 1008885487810838544) (lf 882796790993518630) (lf 30239724199943)) (node (lf 15772377291) (lf 1134999473396580392) (lf 15772377291) (lf 15772377291)) (node (lf 8121098345) (lf 891817739512496148) (lf 8121098345) (lf 8121098345))) (node (node (lf 9887580933094851559428) (lf 3227987) (lf 76969840771084) (lf 9887580933094851559428)) (node (lf 129205167022219) (lf 9298140877041540218896) (lf 1062960569982206000) (lf 129205167022219)) (node (lf 8929188018558074372242) (lf 8855446057362144362542) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194287) (lf 1044940128051331110) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 131954482479139) (lf 891794094777729044) (lf 14161207443)) (node (lf 134152768077972) (lf 102262634922008) (lf 7748524331441874059332) (lf 134152768077972)) (node (lf 6510256153) (lf 8043735292514105196622) (lf 6510256153) (lf 6510256153)) (node (lf 16577880247) (lf 1044957721445335096) (lf 16577880247) (lf 16577880247))) (node (node (lf 86322065875085) (lf 1008901984982138926) (lf 9003056024455457079316) (lf 86322065875085)) (node (lf 1564735) (lf 8264979100320919928860) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450695200) (lf 891817738707189768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 1098989367538212938) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 7453313342881852227592) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 7084306408210998558736) (lf 9002920926362240368678) (lf 8486285992611741450374)) (node (lf 1941725) (lf 102266125090874) (lf 1941725) (lf 1941725)) (node (lf 7449960523) (lf 1062930883168428052) (lf 7449960523) (lf 7449960523))) (node (node (lf 11610988677) (lf 3440993) (lf 882782497342357516) (lf 11610988677)) (node (lf 26941189316623) (lf 981870486713761816) (lf 891813885987225656) (lf 26941189316623)) (node (lf 6241820693) (lf 927841586850152502) (lf 6241820693) (lf 6241820693)) (node (lf 132507192107241) (lf 909820589593149482) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537312389) (lf 107215269134360) (lf 7453250299084138692628) (lf 10537312389)) (node (lf 101717107859607) (lf 963886874261880856) (lf 9003074065242245660740) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 1135020364117508174) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 134153237332028) (lf 8389615675) (lf 8389615675))) (node (node (lf 778255) (lf 1135014320964337722) (lf 107756703318052) (lf 778255)) (node (lf 140750441922744) (lf 8043744272225569259548) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876131) (lf 1098953083654496264) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 1062970471157170268) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 8560172030501967134728) (lf 13356032135)) (node (lf 57727649128485) (lf 6862972500923845558288) (lf 7748542331546732412970) (lf 57727649128485)) (node (lf 13893165199) (lf 1080981569856733270) (lf 13893165199) (lf 13893165199)) (node (lf 68727060930661) (lf 122608700391460) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745222791) (lf 3309933) (lf 882782497342455820) (lf 11745222791)) (node (lf 35737416622097) (lf 95669054717976) (lf 8707755016679445807160) (lf 35737416622097)) (node (lf 134705007206549) (lf 8265096210403906191418) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662547) (lf 111063492804656) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677893641) (lf 878307490923020316) (lf 8560117993903508357140) (lf 1677893641)) (node (lf 35737953443865) (lf 774711505353768988) (lf 9003002015344788996178) (lf 35737953443865)) (node (lf 12839492374438441861204) (lf 1008923972329013334) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889558109) (lf 1062957277017636932) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 2214830105) (lf 113262784872526) (lf 1098979471933243428) (lf 2214830105)) (node (lf 15369674949) (lf 1008900885806055464) (lf 15369674949) (lf 15369674949)) (node (lf 7047258149) (lf 882782499154460684) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 7231754255613330292744) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 990866690986508296) (lf 1106053)) (node (lf 352291) (lf 138551552344184) (lf 1098989367538040868) (lf 352291)) (node (lf 7046995977) (lf 8265069178910537269288) (lf 7046995977) (lf 7046995977)) (node (lf 16577798375) (lf 860278798225293332) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885902347) (lf 3424585) (lf 666609714691473420) (lf 2885902347)) (node (lf 10994520702000933650442) (lf 9298023783451228373008) (lf 134148203708464) (lf 10994520702000933650442)) (node (lf 102157552558725185994768402) (lf 864786794020339758) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980484269) (lf 860280998456541222) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812111379) (lf 3391869) (lf 8117513225325939146764) (lf 1812111379)) (node (lf 12550824083) (lf 1135002771930857496) (lf 1098986069003108412) (lf 12550824083)) (node (lf 6510272597) (lf 8855401031261475225664) (lf 6510272597) (lf 6510272597)) (node (lf 139104664461525) (lf 1004423675128807474) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 33537051025429) (lf 107215270019136) (lf 9002902902068126203924) (lf 33537051025429)) (node (lf 1126004372998078634) (lf 8264925057125391384604) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353181) (lf 1004384089891045384) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609204256988) (lf 1098987168514957382) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 74770817613832) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 6198808649475800924176) (lf 828753594928267302) (lf 88859811084653856798556166)) (node (lf 1663173) (lf 954858790057574446) (lf 1663173) (lf 1663173)) (node (lf 108807751488355205487820840) (lf 909808494965243924) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1206980094170578948) (lf 3391835) (lf 990868890009763852) (lf 1206980094170578948)) (node (lf 8633913990596238000266) (lf 1080943083460100112) (lf 1044956066809086000) (lf 8633913990596238000266)) (node (lf 6241820755) (lf 1135002771931463726) (lf 6241820755) (lf 6241820755)) (node (lf 16040911023) (lf 1098983323579875366) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 878297594512916496) (lf 1044916484390027284) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 963875879145439256) (lf 9002902928456405270596) (lf 31339772796967)) (node (lf 991329) (lf 9298113889528636407886) (lf 991329) (lf 991329)) (node (lf 1112522164304265398) (lf 122608700391484) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 121506572181645) (lf 878307492667850806) (lf 91263491948580) (lf 121506572181645)) (node (lf 516143) (lf 7822284264148849655836) (lf 516143) (lf 516143)) (node (lf 843877) (lf 1004413776705437704) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 1004423677276291154) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3162419) (lf 9002839845076273135624) (lf 1105927)) (node (lf 26940786663461) (lf 756683910288834576) (lf 9003056034351061729318) (lf 26940786663461)) (node (lf 14832672909) (lf 963875884916981824) (lf 14832672909) (lf 14832672909)) (node (lf 16040960235) (lf 91265840758820) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154255887) (lf 3539297) (lf 1044912086343614476) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 94569274605592) (lf 1044936275599523896) (lf 91277957943850287122169870)) (node (lf 64327672045637) (lf 9298167919530025418806) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248952553) (lf 1004423674591936554) (lf 17248952553) (lf 17248952553))) (node (node (lf 954848892909928580) (lf 117660831105048) (lf 882786895388868628) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 1008923970718318616) (lf 9002956972751445442630) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 963886876543598676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 909834889686761540) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319055) (lf 963877535526600768) (lf 120952453464100) (lf 1319055)) (node (lf 1597507) (lf 8855419025868775440412) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 76972189581324) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 1098999263142862940) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1677860873) (lf 3408193) (lf 8560181037701221892104) (lf 1677860873)) (node (lf 31339370061833) (lf 7895990169053459496976) (lf 9002920928561263624234) (lf 31339370061833)) (node (lf 1695889) (lf 1135026964408533082) (lf 1695889) (lf 1695889)) (node (lf 1639378441399517284) (lf 111063492804644) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1187857) (lf 3408241) (lf 990868890009960460) (lf 1187857)) (node (lf 62126769446953) (lf 113261241024536) (lf 8707773031077955321912) (lf 62126769446953)) (node (lf 1098999269653364884) (lf 1008908579166224442) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315731) (lf 120959097602096) (lf 16846315731) (lf 16846315731))) (node (node (lf 1269787) (lf 1008892084880695324) (lf 891794094777925652) (lf 1269787)) (node (lf 11511308765289750265880) (lf 7822176177757792567324) (lf 9003074085033454960744) (lf 11511308765289750265880)) (node (lf 123709890978005) (lf 1008926171352268890) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329235005) (lf 1098986069003329604) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214797329) (lf 1080980466318344227) (lf 127550328635428) (lf 2214797329)) (node (lf 47834057990151) (lf 6862972514117985091624) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 909832137485139980) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 666607514862911496) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 747672308155727880) (lf 1597573)) (node (lf 1466531) (lf 783705503086870544) (lf 1044956066809085988) (lf 1466531)) (node (lf 58829979639883) (lf 9298113868637915480104) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911015) (lf 860285395295158292) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3260747) (lf 7748299120674179547148) (lf 11476770955)) (node (lf 102816082665643) (lf 8043735258429244735504) (lf 990899676335603760) (lf 102816082665643)) (node (lf 120410953392339) (lf 927837188803641390) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211023) (lf 105014501015590) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570256915) (lf 3539325) (lf 8707854071681992327180) (lf 5570256915)) (node (lf 133603213598867) (lf 981884780365135896) (lf 1098987168514752572) (lf 133603213598867)) (node (lf 794711) (lf 9298140903429819285568) (lf 794711) (lf 794711)) (node (lf 1135041812513980628) (lf 101161445589048) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 51129505521677) (lf 119859855065178) (lf 8707773011286746021908) (lf 51129505521677)) (node (lf 68723839311931) (lf 7084369465202851627036) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 1004393985495842824) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 1004423676739420234) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 1044909887320358920) (lf 2483134469)) (node (lf 127005338443943) (lf 7822122127965194256400) (lf 8560118003799113007142) (lf 127005338443943)) (node (lf 14832722117) (lf 1135002775152721966) (lf 14832722117) (lf 14832722117)) (node (lf 1080992019110461608) (lf 1004418175557320724) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10537246859) (lf 3178845) (lf 747674507178983436) (lf 10537246859)) (node (lf 15839109290) (lf 94568469200920) (lf 1099005860212703280) (lf 15839109290)) (node (lf 51132995625029) (lf 7822284278442500816950) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856946225) (lf 105014769451050) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 83418980732527781374738436) (lf 107212048367632) (lf 747678906030800916) (lf 83418980732527781374738436)) (node (lf 30239992635415) (lf 105561169854488) (lf 9002920942854914785348) (lf 30239992635415)) (node (lf 1794139) (lf 963883578008715342) (lf 1794139) (lf 1794139)) (node (lf 8121131113) (lf 111057050353724) (lf 8121131113) (lf 8121131113))) (node (node (lf 990879889489084556) (lf 107214598504502) (lf 1044926379994693668) (lf 990879889489084556)) (node (lf 1564847) (lf 7822347314543632957468) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 990866691188293640) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 1062964968028782655) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 990866690986704904) (lf 9597689991)) (node (lf 31339370061863) (lf 837764098355052560) (lf 7453313361573549899818) (lf 31339370061863)) (node (lf 1695823) (lf 1135012670757371968) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 14965669924) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239495) (lf 3260771) (lf 7231952416195958210572) (lf 3154239495)) (node (lf 855780147877691534) (lf 864783491727163416) (lf 7748515317645549535288) (lf 855780147877691534)) (node (lf 121510330785989) (lf 7822284280641524072506) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852679251) (lf 105015708942384) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838921751) (lf 10939727896) (lf 1044916484390125588) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 119854821228568) (lf 9003056051943247773766) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 8855446078252865290324) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 945863680263340100) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269903) (lf 107215269593152) (lf 101159096746020) (lf 1269903)) (node (lf 680003) (lf 1008892086491807772) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 860280996711710732) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 1099005860212703327) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 92918464454791) (lf 3522881) (lf 8117513223126915891208) (lf 92918464454791)) (node (lf 89464347826477860678582280) (lf 9297942718657935556624) (lf 891813885987192880) (lf 89464347826477860678582280)) (node (lf 1974497) (lf 131952939040880) (lf 1974497) (lf 1974497)) (node (lf 132507057873069) (lf 122609640030244) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26940249612301) (lf 3539313) (lf 7305793435686459179020) (lf 26940249612301)) (node (lf 11216124835161333678120) (lf 123156845821976) (lf 9002956965054864048184) (lf 11216124835161333678120)) (node (lf 1761367) (lf 1135009369001230394) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 129755190755376) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957988797898440714) (lf 1135014318951071772) (lf 1044916484390223892) (lf 85232590957988797898440714)) (node (lf 106115288719529) (lf 783720903631814684) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832853205) (lf 1080987063925211232) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672658288700) (lf 1004413780866187334) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830161) (lf 1080981571400237142) (lf 1062957271447273508) (lf 6509830161)) (node (lf 963883583311200390) (lf 783718702192640040) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443580645) (lf 990896930777956364) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 7305577260705321746440) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3391763) (lf 9002677715489687502856) (lf 155653)) (node (lf 15100813469) (lf 1080987068958376032) (lf 1044943972181000228) (lf 15100813469)) (node (lf 7047012421) (lf 9297996775047603634216) (lf 7047012421) (lf 7047012421)) (node (lf 1099008067021611204) (lf 1062954524816015372) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 92368171745412) (lf 3293509) (lf 9003001974662858768392) (lf 92368171745412)) (node (lf 101166412513416) (lf 8855274904083629555728) (lf 1062950674377408560) (lf 101166412513416)) (node (lf 1728595) (lf 819750797746552878) (lf 1728595) (lf 1728595)) (node (lf 132507057823917) (lf 127550328922148) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035244966473436856328) (lf 3342709) (lf 8560181039900245147660) (lf 10035244966473436856328)) (node (lf 63225878470707) (lf 864786790262095896) (lf 9003074058645175894072) (lf 63225878470707)) (node (lf 135804116164807) (lf 927847084408291392) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250681428) (lf 134155384815664) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12550627475) (lf 963877533915988008) (lf 8560172037099036901396) (lf 12550627475)) (node (lf 67624059232307) (lf 1008900885000749084) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218709) (lf 105014501302310) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 990900776048754758) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1204363) (lf 3490079) (lf 8560036922513145774088) (lf 1204363)) (node (lf 1315106069256880132) (lf 954842291477086224) (lf 1099008059235991588) (lf 1315106069256880132)) (node (lf 12175328519691862294538) (lf 9298167911833444024360) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1908841) (lf 882810540257738772) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3490127) (lf 747674506507878412) (lf 7453250302387237781643)) (node (lf 129204227498123) (lf 8265105194513416765456) (lf 1044943972181000240) (lf 129204227498123)) (node (lf 133605361377491) (lf 8855401021365870575662) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194347) (lf 1004413778718703654) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 3506559) (lf 828743699055018004) (lf 12013707411)) (node (lf 16443187349) (lf 864793387331960856) (lf 1098999263142838332) (lf 16443187349)) (node (lf 8120885273) (lf 9298239982621621616704) (lf 8120885273) (lf 8120885273)) (node (lf 7986798647) (lf 945860937456959544) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127537679366701088780) (lf 11544060024) (lf 8560280123490093989908) (lf 85837127537679366701088780)) (node (lf 11658900736126696767516) (lf 7084387479601361141788) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1827023) (lf 74773166522376) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 1062960569982378058) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9463472261) (lf 3244331) (lf 828737102253850632) (lf 9463472261)) (node (lf 127005875298439) (lf 9297861653864642740240) (lf 8560172046994641551398) (lf 127005875298439)) (node (lf 1810629) (lf 864793394579767354) (lf 1810629) (lf 1810629)) (node (lf 1925227) (lf 1044957719029415956) (lf 1925227) (lf 1925227))) (node (node (lf 11611021453) (lf 3318163) (lf 7453250294686092181516) (lf 11611021453)) (node (lf 1433647) (lf 927827290380009496) (lf 8560172053591711318066) (lf 1433647)) (node (lf 64327135158293) (lf 7822347328837284118582) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132323242032) (lf 891806191083634730) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10537312403) (lf 95668450738200) (lf 9002758786880050085908) (lf 10537312403)) (node (lf 101717107957927) (lf 1008919572671741976) (lf 9003002007648207601732) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 8855446074954330406990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 127556167467068) (lf 2056315) (lf 2056315))) (node (node (lf 221199) (lf 1008913531397734458) (lf 97859890708516) (lf 221199)) (node (lf 96718788228421268288176160) (lf 8265096193911231774748) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925349) (lf 1062954524547579912) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 1044956072647655516) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 7453367386077380771848) (lf 13355835527)) (node (lf 57727112241161) (lf 1080958478233501712) (lf 8707746001783609655338) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 1080980470345105492) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224444023324234301610) (lf 6375833636) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745239183) (lf 3178861) (lf 8560117989505461846028) (lf 11745239183)) (node (lf 35737416622121) (lf 1080956277062172696) (lf 7453376419664914595896) (lf 35737416622121)) (node (lf 134704470319253) (lf 7896134307331279798330) (lf 134704470319253) (lf 134704470319253)) (node (lf 7718199347) (lf 122608700391472) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429905047) (lf 107213927710748) (lf 7305739396888977145876) (lf 14429905047)) (node (lf 31339772715033) (lf 131949449314328) (lf 9003002010946742485066) (lf 31339772715033)) (node (lf 53332555767837) (lf 8265123247394833252438) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084829) (lf 1044942878508122180) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1564815) (lf 1008919577168183374) (lf 990893079265738788) (lf 1564815)) (node (lf 1613893) (lf 783720904437121064) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 828739303625916428) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 630578717843881992) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 74770817515528) (lf 155655)) (node (lf 1008911880453062800) (lf 131949449314339) (lf 990902974870536228) (lf 1008911880453062800)) (node (lf 7047012361) (lf 864783495485456424) (lf 7047012361) (lf 7047012361)) (node (lf 7986798663) (lf 105013292859412) (lf 7986798663) (lf 7986798663))) (node (node (lf 1812045835) (lf 3260743) (lf 666609713080860684) (lf 1812045835)) (node (lf 1044936279962468488) (lf 8265006115321614434320) (lf 120952453562416) (lf 1044936279962468488)) (node (lf 50033618214931) (lf 7896071250339426730030) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980484325) (lf 129757338239012) (lf 16980484325) (lf 16980484325))) (node (node (lf 720655664502898824) (lf 3187075) (lf 8117477196528920117260) (lf 720655664502898824)) (node (lf 12550856883) (lf 1008901980485435416) (lf 990899676335603772) (lf 12550856883)) (node (lf 1108007568553951382) (lf 954868682172563520) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664576213) (lf 891810589130145842) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698373275) (lf 1135014319756378152) (lf 8117459186528457113620) (lf 14698373275)) (node (lf 138001260109995) (lf 6862972507520915324956) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 630578720997998600) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 1062958376529264710) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 8560054936911655288840) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1080943082922508304) (lf 990883183661023270) (lf 56628540203047)) (node (lf 14698504331) (lf 819750801236213806) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642281) (lf 891794096455729172) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887580933094851559428) (lf 3277139) (lf 891789696731217932) (lf 9887580933094851559428)) (node (lf 6862972516324592599178) (lf 8855446040869469945872) (lf 1098989367538040880) (lf 6862972516324592599178)) (node (lf 8929206032956583854226) (lf 1008901982096457774) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040943823) (lf 1044957720237375526) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 79167186206736) (lf 909808493555646484) (lf 12013756563)) (node (lf 16376021140) (lf 1135009369000722456) (lf 8117459212916736180292) (lf 16376021140)) (node (lf 991317) (lf 8265096221399022469198) (lf 991317) (lf 991317)) (node (lf 16577781975) (lf 1098983324787834936) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230805) (lf 1080971124630487086) (lf 9003074038853966594068) (lf 121506572230805)) (node (lf 532543) (lf 8855274910680699322396) (lf 532543) (lf 532543)) (node (lf 17248821469) (lf 1004411577682149384) (lf 17248821469) (lf 17248821469)) (node (lf 2056431) (lf 1099000918181838922) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 8117396129536604045320) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 7822176171160722800656) (lf 8707809049979369701414) (lf 8486322021408760414342)) (node (lf 1810573) (lf 1135009372222488634) (lf 1810573) (lf 1810573)) (node (lf 8255266891) (lf 1062972117538930708) (lf 8255266891) (lf 8255266891))) (node (node (lf 11611119757) (lf 3473761) (lf 891789696731316236) (lf 11611119757)) (node (lf 61026184060967) (lf 1008892084880637976) (lf 909828284765143096) (lf 61026184060967)) (node (lf 7852433477) (lf 9298086854736732602422) (lf 7852433477) (lf 7852433477)) (node (lf 16175194349) (lf 945860936517435434) (lf 16175194349) (lf 16175194349))) (node (node (lf 117108525670533) (lf 113262784528408) (lf 9002776801278559600660) (lf 117108525670533)) (node (lf 135802102669479) (lf 1008922871206674456) (lf 9002920943954426413126) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 8043744303011894837332) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 891820491177246788) (lf 8255135803) (lf 8255135803))) (node (node (lf 86441664369572614215221262) (lf 927848738507571264) (lf 108856349163556) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 8265105201110486532124) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 860268902083624972) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 1062970465587028060) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 8707745983091911983112) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 7084333429808762830864) (lf 8117477213021594533930) (lf 31338833158153)) (node (lf 8781650092016033906830) (lf 117659287879766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408036) (lf 108864469516324) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706439) (lf 3342701) (lf 891789696731414540) (lf 13892706439)) (node (lf 62126769446959) (lf 100067101294616) (lf 9002902921859335503928) (lf 62126769446959)) (node (lf 134704470204565) (lf 9298113878533520130106) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 122609103093808) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825410069) (lf 927848736091652124) (lf 8707691946493453205524) (lf 3825410069)) (node (lf 66524816023593) (lf 6862945485923151052828) (lf 9003074072938827055186) (lf 66524816023593)) (node (lf 12839366271999406669852) (lf 9298167937122211463254) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492541) (lf 1062957271447494724) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2214830097) (lf 1135020368882270286) (lf 107756703416356) (lf 2214830097)) (node (lf 1026937276495052932) (lf 1080958479844114472) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 891817738975625228) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 7305541231908302716936) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1044909887320260616) (lf 1138821)) (node (lf 417827) (lf 702640708586242064) (lf 990907372917112868) (lf 417827)) (node (lf 860169) (lf 927833890268758056) (lf 860169) (lf 860169)) (node (lf 15638257863) (lf 860280997248581652) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033517067) (lf 3162443) (lf 7231790286609372577804) (lf 5033517067)) (node (lf 10994736881380318601250) (lf 7822347307946563190800) (lf 891820483057057840) (lf 10994736881380318601250)) (node (lf 102158438002440724053245970) (lf 9298023799943902789678) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298240007368016167084) (lf 105014500917286) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3422724115) (lf 3416479) (lf 8707809035685718540300) (lf 3422724115)) (node (lf 16308986035) (lf 837769590141796376) (lf 990900775847247932) (lf 16308986035)) (node (lf 712789) (lf 963875881427320896) (lf 712789) (lf 712789)) (node (lf 16980549861) (lf 1044940128856637490) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 113262785298510) (lf 7748542319452104507412) (lf 33537051025421)) (node (lf 1126004372998078618) (lf 8855220867485170778140) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811344028) (lf 105012487553032) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056879) (lf 945866978798223434) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 882780298319101960) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 6420169578360718196752) (lf 7231952430489609371686) (lf 88859811120682653817520134)) (node (lf 1810635) (lf 1008901985586118702) (lf 1810635) (lf 1810635)) (node (lf 132506789404841) (lf 1004413777510744084) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1206980094371930116) (lf 3473755) (lf 1044912086343516172) (lf 1206980094371930116)) (node (lf 8633913991695749628042) (lf 9298239956233342550032) (lf 1062970465587003440) (lf 8633913991695749628042)) (node (lf 5704933445) (lf 7084387493895012302902) (lf 5704933445) (lf 5704933445)) (node (lf 16040714415) (lf 1098969576328912934) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 878307490117713936) (lf 1062930883167944724) (lf 1220629)) (node (lf 31339772698647) (lf 981890277923356696) (lf 8117477227315245695044) (lf 31339772698647)) (node (lf 794649) (lf 8043744299713359953998) (lf 794649) (lf 794649)) (node (lf 66528440393785) (lf 108864469516348) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 720662262378037388) (lf 927848737836482614) (lf 882796790993436708) (lf 720662262378037388)) (node (lf 1581247) (lf 8265006121918684200988) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 945860934235734024) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 1044950575089516626) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 882780298319200264) (lf 2617319431)) (node (lf 31338833174565) (lf 9297915697060171284496) (lf 909820588183650346) (lf 31338833174565)) (node (lf 15906414733) (lf 1008911881190768704) (lf 15906414733) (lf 15906414733)) (node (lf 16846266603) (lf 105014769303588) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301739535) (lf 3162467) (lf 1062926485121531916) (lf 5301739535)) (node (lf 91277957943850287122137102) (lf 783718697226534936) (lf 1098979471933276216) (lf 91277957943850287122137102)) (node (lf 51132995510293) (lf 1080963974181027894) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153054011731837160) (lf 1044940128319766570) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237015) (lf 123156241842200) (lf 909808493555744788) (lf 1237015)) (node (lf 9076653869361651925158) (lf 117655797940248) (lf 8560280150977884684358) (lf 9076653869361651925158)) (node (lf 1810525) (lf 8265123246295321624660) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 909834883244310596) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564833) (lf 981891934036115520) (lf 127550328537124) (lf 1564833)) (node (lf 565315) (lf 981870488727535644) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 860278797688422412) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 1062977068226936936) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2751602697) (lf 3440961) (lf 8707754990291166740488) (lf 2751602697)) (node (lf 57728186064937) (lf 8264925050528321617936) (lf 882803388063301680) (lf 57728186064937)) (node (lf 16175079631) (lf 1080987067414872160) (lf 16175079631) (lf 16175079631)) (node (lf 1639378441600868452) (lf 111057050353700) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9346855575561) (lf 3457393) (lf 1044912086343712780) (lf 9346855575561)) (node (lf 62125695639569) (lf 116559775957016) (lf 9002920936257845018680) (lf 62125695639569)) (node (lf 1098995421161226388) (lf 9298167921729048674362) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315699) (lf 120952655151152) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959660571) (lf 1008913529384468508) (lf 909808493555843092) (lf 3959660571)) (node (lf 11511308769138242289688) (lf 8264898035527627112476) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 15101305051) (lf 9298167939321234718810) (lf 15101305051) (lf 15101305051)) (node (lf 68726792364093) (lf 1099000917779185732) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4362346521) (lf 116561319755860) (lf 891820483057057828) (lf 4362346521)) (node (lf 98531217821735768159698950) (lf 7084333443002902364200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 909804096918732812) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 6789068426640514777096) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 6789149491433807593480) (lf 1138823)) (node (lf 1315073083908046852) (lf 819734300642705424) (lf 1062970465587003428) (lf 1315073083908046852)) (node (lf 50033081278475) (lf 8265105207707556298792) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781959) (lf 860288693830090772) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 3293515) (lf 8117234002149041668108) (lf 13624254603)) (node (lf 96218878664843) (lf 8265096187314162008080) (lf 1044942872669356080) (lf 96218878664843)) (node (lf 133605092925651) (lf 8265096203806836424750) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584210991) (lf 882810541465698342) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570453523) (lf 3359103) (lf 9003001976861882023948) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 1008906378532012056) (lf 990902974870536252) (lf 8929061901273685835922)) (node (lf 8120967255) (lf 8855446067257749012544) (lf 8120967255) (lf 8120967255)) (node (lf 2023543) (lf 882810542673657912) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 123156846370912) (lf 9002920916466635718676) (lf 33537050976269)) (node (lf 68723570860061) (lf 7600878299267658596380) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 860280996443275272) (lf 778319) (lf 778319)) (node (lf 909407) (lf 1044946177043005514) (lf 909407) (lf 909407)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 1062924286098276360) (lf 4630618117)) (node (lf 100616656707719) (lf 8043483056850111528976) (lf 9002839861568947552294) (lf 100616656707719)) (node (lf 15906463941) (lf 864791195556511798) (lf 15906463941) (lf 15906463941)) (node (lf 1080992019110461608) (lf 990873288258060308) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11610988683) (lf 3244381) (lf 6789149493632830849036) (lf 11610988683)) (node (lf 129753983303820) (lf 783712100156669976) (lf 1099008059235991600) (lf 129753983303820)) (node (lf 64327672045651) (lf 8043645207327418089526) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129722695729) (lf 882810541734133802) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10182981046451145187346) (lf 107212852920344) (lf 7453232284685629177876) (lf 10182981046451145187346)) (node (lf 93694038668630720082395158) (lf 1135012667535654936) (lf 8117513256112264724548) (lf 93694038668630720082395158)) (node (lf 51133398278219) (lf 9298122896727891165262) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 115461539381308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 990878240020267148) (lf 1135014320695902262) (lf 1098969576328445988) (lf 990878240020267148)) (node (lf 1581121) (lf 7896134290838605381660) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1004423672310235144) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 1062964973599031378) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 1044909887320457224) (lf 10134560903)) (node (lf 26940786663433) (lf 864785696119324688) (lf 909820588183748650) (lf 26940786663433)) (node (lf 61028197556295) (lf 981897980007891022) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 105015306240036) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 3309923) (lf 7305739392490930634764) (lf 5301723143)) (node (lf 1071961176664260774) (lf 927833887449874456) (lf 8117450199120411656248) (lf 1071961176664260774)) (node (lf 134705007206611) (lf 8265006138411358617658) (lf 134705007206611) (lf 134705007206611)) (node (lf 7852679219) (lf 12818284592) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 8053612568) (lf 1062930883168043028) (lf 12282159251)) (node (lf 1515577) (lf 1135026961187029016) (lf 9003074066341757288518) (lf 1515577)) (node (lf 68725718605909) (lf 1008922872817385556) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 1004418178778546244) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564827) (lf 1135012667535679552) (lf 882806686598234148) (lf 1564827)) (node (lf 1614019) (lf 9298167905236374257692) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 765688908842614796) (lf 1990819) (lf 1990819)) (node (lf 1157563658807279808) (lf 1099005867393450088) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 92918464454789) (lf 3547567) (lf 8560235080896750436360) (lf 92918464454789)) (node (lf 101716168335497) (lf 7084369458605781860368) (lf 909828284765110320) (lf 101716168335497)) (node (lf 1843345) (lf 1135039059036438640) (lf 1843345) (lf 1843345)) (node (lf 16980484331) (lf 120959097602084) (lf 16980484331) (lf 16980484331))) (node (node (lf 10035172900632860393480) (lf 3178869) (lf 8560172032700990390284) (lf 10035172900632860393480)) (node (lf 11216124826914795094032) (lf 131952938975256) (lf 8560280143281303289912) (lf 11216124826914795094032)) (node (lf 5839151175) (lf 7822347334334842257472) (lf 5839151175) (lf 5839151175)) (node (lf 68727329415253) (lf 129749620613168) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10537361555) (lf 107213927809064) (lf 1062930883168141332) (lf 10537361555)) (node (lf 12953526441) (lf 864785696924631068) (lf 12953526441) (lf 12953526441)) (node (lf 121510733455517) (lf 9298240000213807661152) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672121417788) (lf 945864786217418822) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6510092321) (lf 117660831383638) (lf 1098986069003108388) (lf 6510092321)) (node (lf 1035941177349128326) (lf 7084369471799921393704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638241477) (lf 990868890211549196) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 7453151213295266594824) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 747672307484622856) (lf 286725)) (node (lf 12953329809) (lf 123156242038880) (lf 1062958370958917668) (lf 12953329809)) (node (lf 4765294601) (lf 7600923341861002149928) (lf 4765294601) (lf 4765294601)) (node (lf 1892455) (lf 1062926485121916940) (lf 1892455) (lf 1892455))) (node (node (lf 92368641532038) (lf 3342661) (lf 8707908112678497615880) (lf 92368641532038)) (node (lf 127555698237606) (lf 9297996761853464100880) (lf 1098979471933243440) (lf 127555698237606)) (node (lf 50033618231379) (lf 7084387489496965791790) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980517101) (lf 127558314950692) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956873) (lf 3252619) (lf 8707754992490189996044) (lf 9731956873)) (node (lf 11289668611578869858322) (lf 927837185984806936) (lf 891820483057057852) (lf 11289668611578869858322)) (node (lf 118211661586583) (lf 9298086860234290741312) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724918087124272316500) (lf 860288695843356722) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14698111123) (lf 1008913530189774888) (lf 8707745989688981749780) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 1080958479038808092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 107764958093380) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527069) (lf 1004423676470984774) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597579) (lf 3522847) (lf 7231889363602151653384) (lf 1597579)) (node (lf 1368103) (lf 963849490866044944) (lf 7453250308979743342630) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1080956277599633448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161895) (lf 882786897200971796) (lf 7584161895) (lf 7584161895))) (node (node (lf 1155085) (lf 3539279) (lf 76969035464716) (lf 1155085)) (node (lf 102816082649227) (lf 8855401004873196158992) (lf 1062958370958917680) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 963865985822670894) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194343) (lf 945860936248999974) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 3539327) (lf 81367887282196) (lf 14161191059)) (node (lf 12349489300) (lf 1008908577555300376) (lf 1062977062656868412) (lf 12349489300)) (node (lf 794709) (lf 1135012667536113728) (lf 794709) (lf 794709)) (node (lf 7986667575) (lf 990893079467360312) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280084) (lf 138551552737404) (lf 8707854076080038838292) (lf 85837127663781805736280084)) (node (lf 1423205656064114716) (lf 7600896313666168111132) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1843297) (lf 882810539452432392) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 1062972121162809418) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 7231952413996934955016) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 774711504548462608) (lf 8707745999584586399782) (lf 6715398561535624495238)) (node (lf 1941701) (lf 927843789363068986) (lf 1941701) (lf 1941701)) (node (lf 7315742795) (lf 1062930883168165908) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049477) (lf 3375457) (lf 828739301008605196) (lf 95118293049477)) (node (lf 26941189349415) (lf 954848888546885656) (lf 8707746006181656166450) (lf 26941189349415)) (node (lf 6241820741) (lf 8043708257722201391158) (lf 6241820741) (lf 6241820741)) (node (lf 13577380161132323209264) (lf 909820588183773226) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 117108525670547) (lf 107214597963800) (lf 6789167512429386874900) (lf 117108525670547)) (node (lf 101717107957911) (lf 113257751363608) (lf 8707908145663846449220) (lf 101717107957911)) (node (lf 121510733439179) (lf 1008919574282502222) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615731) (lf 129755190755388) (lf 8389615731) (lf 8389615731))) (node (node (lf 778267) (lf 1080971125435793466) (lf 101158828245028) (lf 778267)) (node (lf 96718788228421268019740704) (lf 8855392004271011168284) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990885) (lf 1062924286098661384) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 1044956066809110620) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 7748515291257270468616) (lf 11208417415)) (node (lf 31339370061861) (lf 94567664648208) (lf 7453376411968333201450) (lf 31339370061861)) (node (lf 13893198023) (lf 116559776251988) (lf 13893198023) (lf 13893198023)) (node (lf 1941613) (lf 107764957872164) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3244397) (lf 8707691942095406694412) (lf 11745222795)) (node (lf 26941189333009) (lf 92367030124568) (lf 8117459206319666413624) (lf 26941189333009)) (node (lf 134705007206597) (lf 8265069188806141919290) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 108864469516336) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 878301993364799516) (lf 7453313349478921994260) (lf 963870385950048390)) (node (lf 66524279136297) (lf 1135039055815114776) (lf 9003074068540780544074) (lf 66524279136297)) (node (lf 68725987057693) (lf 981902374564741206) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 1044942872669577284) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8191210140627507527822) (lf 1008919579315667022) (lf 1044936275599491108) (lf 8191210140627507527822)) (node (lf 6778691653) (lf 819749701456150568) (lf 6778691653) (lf 6778691653)) (node (lf 7852597349) (lf 105012756185100) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 6789032397843495747592) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 882780298319003656) (lf 155659)) (node (lf 303139) (lf 131954482544752) (lf 1044946171204288548) (lf 303139)) (node (lf 860229) (lf 9298023796645367906344) (lf 860229) (lf 860229)) (node (lf 6912794663) (lf 81370236092436) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3293511) (lf 666609713886167052) (lf 2885787659)) (node (lf 127555698237576) (lf 8855301925681393827856) (lf 127550328635440) (lf 127555698237576)) (node (lf 63228026183699) (lf 8265006131814288850990) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104127590573) (lf 134153237332004) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 3219847) (lf 8707773006888699510796) (lf 1204243)) (node (lf 12282388627) (lf 1080959575597105176) (lf 1044942872669356092) (lf 12282388627)) (node (lf 1108007568553853078) (lf 9298113881832055013440) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549875) (lf 909824987639660594) (lf 16980549875) (lf 16980549875))) (node (node (lf 8043618171440365453450) (lf 107214598930486) (lf 8560181044298291658772) (lf 8043618171440365453450)) (node (lf 138001260044443) (lf 7084333436405832597532) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353237) (lf 860268901815189512) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609606910172) (lf 1062958370959122502) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1089541) (lf 3227941) (lf 801715503818473480) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 79172890460176) (lf 1044926379994775590) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 837765199745728558) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584161833) (lf 1004411578487455764) (lf 7584161833) (lf 7584161833))) (node (node (lf 1206973497100812292) (lf 3293523) (lf 909804095509135372) (lf 1206973497100812292)) (node (lf 8633913991695816810658) (lf 1008885489422041104) (lf 1062964968028782640) (lf 8633913991695816810658)) (node (lf 8929206034056095482002) (lf 1080959576134516782) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040943791) (lf 1062954526560845862) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 79169333690384) (lf 945837291111481364) (lf 14161240211)) (node (lf 16376070292) (lf 927847081589604376) (lf 8560181070686570725444) (lf 16376070292)) (node (lf 696345) (lf 8855392031758801862734) (lf 696345) (lf 696345)) (node (lf 16577781943) (lf 107764957872188) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223348365) (lf 95668451344430) (lf 91262686642212) (lf 88521223348365)) (node (lf 516155) (lf 837755300651417628) (lf 516155) (lf 516155)) (node (lf 15101304993) (lf 909832137216704520) (lf 15101304993) (lf 15101304993)) (node (lf 2056383) (lf 990907379560972370) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 8560117987306438590472) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 8264898028930557345808) (lf 8560280133385698639910) (lf 8486322024707295297670)) (node (lf 1941645) (lf 927847087897952320) (lf 1941645) (lf 1941645)) (node (lf 7181262891) (lf 1098983322371915796) (lf 7181262891) (lf 7181262891))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 945832893065068556) (lf 6346382602072256233604)) (node (lf 25841409253391) (lf 85769960259608) (lf 945857082320977976) (lf 25841409253391)) (node (lf 5704818709) (lf 8265123229802647207990) (lf 5704818709) (lf 5704818709)) (node (lf 16175194345) (lf 990896932791222314) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295474325) (lf 116561319460888) (lf 828743699055116308) (lf 14295474325)) (node (lf 100617327796375) (lf 1080980466318344216) (lf 8117513257211776352326) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 8265105231896812109908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 891820484734795844) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319067) (lf 954868679756505152) (lf 111055640854564) (lf 1319067)) (node (lf 140750441922720) (lf 963856090218020892) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990887) (lf 666609717040283660) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 1062972122370768988) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1122313) (lf 3350935) (lf 9002893888271801679880) (lf 1122313)) (node (lf 57728185999397) (lf 7600842263873569800208) (lf 8560199070791429079082) (lf 57728185999397)) (node (lf 1843407) (lf 1008926174841929818) (lf 1843407) (lf 1843407)) (node (lf 1639371844329750628) (lf 108858027065380) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13892968591) (lf 3285391) (lf 909804095509331980) (lf 13892968591)) (node (lf 62125695688721) (lf 102266124582936) (lf 7748542339243313807416) (lf 62125695688721)) (node (lf 1098999269653364932) (lf 8265105217603160948794) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880275) (lf 115461539381296) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825475609) (lf 963877533110681628) (lf 9002839851673342902292) (lf 3825475609)) (node (lf 66524816023577) (lf 7084306414808068325404) (lf 8707908158857985982556) (lf 66524816023577)) (node (lf 12839492374438441861148) (lf 1135024762164019286) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366109) (lf 1062972120760156228) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362346525) (lf 963886881576763476) (lf 108856349261860) (lf 4362346525)) (node (lf 1630279) (lf 94569275260968) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 891789698409218060) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 8559919828922833928200) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1062924286098178056) (lf 1204357)) (node (lf 1368227) (lf 756683904919994384) (lf 1062964968028782628) (lf 1368227)) (node (lf 1477237857080344584) (lf 9298086847040151207976) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 15638257831) (lf 105013292957716) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3195211) (lf 7305577262904345001996) (lf 9597722763)) (node (lf 10994736874783047434250) (lf 7896134284241535614992) (lf 909834881834975280) (lf 10994736874783047434250)) (node (lf 102158438020455122562727954) (lf 8265069182209072152622) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1957999) (lf 860285396503117862) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3473789) (lf 9002956940865608237068) (lf 5570207763)) (node (lf 16308920467) (lf 864791188308672536) (lf 1044943972181000252) (lf 16308920467)) (node (lf 8120885333) (lf 8265123235300205346880) (lf 8120885333) (lf 8120885333)) (node (lf 16980549845) (lf 1044957721042681906) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069837) (lf 116559776604244) (lf 8117477200926966628372) (lf 51129237069837)) (node (lf 1126004372998013082) (lf 783712105122873372) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794719) (lf 74773166325768) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 1004418179181199434) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 891787497708060680) (lf 4630585349)) (node (lf 100617059377319) (lf 6862891436130552741904) (lf 7453313359374526644262) (lf 100617059377319)) (node (lf 1941707) (lf 1080959579624177710) (lf 1941707) (lf 1941707)) (node (lf 132506789388457) (lf 945860935041040404) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95117487743115) (lf 3490139) (lf 1062926485121433612) (lf 95117487743115)) (node (lf 130303739125901) (lf 1134986279257047056) (lf 1098999263142838320) (lf 130303739125901)) (node (lf 7852433491) (lf 837769594302578742) (lf 7852433491) (lf 7852433491)) (node (lf 8855513644349823500462) (lf 105014769352746) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190542357) (lf 1008913528579162128) (lf 1098959680723779604) (lf 46731190542357)) (node (lf 65424767508519) (lf 1008911876090232856) (lf 8560199085085080240196) (lf 65424767508519)) (node (lf 8120967193) (lf 8265105228598277226574) (lf 8120967193) (lf 8120967193)) (node (lf 8121147449) (lf 108858027065404) (lf 8121147449) (lf 8121147449))) (node (node (lf 8117288054694580748428) (lf 1008913531129298998) (lf 909818389160312868) (lf 8117288054694580748428)) (node (lf 1564859) (lf 8855301932278463594524) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 945830694914506760) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 1044950569250971730) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3227955) (lf 891787497708158984) (lf 4764803079)) (node (lf 22542605918217) (lf 783720902826508304) (lf 7453286339975785627690) (lf 22542605918217)) (node (lf 15906611341) (lf 1080969475228827712) (lf 15906611341) (lf 15906611341)) (node (lf 15906726091) (lf 12818186276) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154239499) (lf 3195235) (lf 1098955282677366796) (lf 3154239499)) (node (lf 96218744414351) (lf 819747494782369816) (lf 7305793459875714990136) (lf 96218744414351)) (node (lf 64327672045589) (lf 1135007169977974838) (lf 64327672045589) (lf 64327672045589)) (node (lf 1990771) (lf 1062954526829281322) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 123158389325848) (lf 945837291111579668) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 1135024762163740696) (lf 9003002008747719229510) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 8855419056655101018196) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315739) (lf 1004413780731969604) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826977) (lf 1008913531800387648) (lf 129749620228132) (lf 1826977)) (node (lf 581699) (lf 9298140883638609985564) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 747674510333100044) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 1062977062656868447) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2751668233) (lf 3473729) (lf 9002902895471056437256) (lf 2751668233)) (node (lf 57727649128457) (lf 8855220860888101011472) (lf 1044932977064558640) (lf 57727649128457)) (node (lf 15101190289) (lf 123156846018656) (lf 15101190289) (lf 15101190289)) (node (lf 139104396091627) (lf 122609103093796) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175854093) (lf 3482023) (lf 1062926485121630220) (lf 26939175854093)) (node (lf 62126769446929) (lf 117659287601176) (lf 8117513249515194957880) (lf 62126769446929)) (node (lf 9003002017000365523092) (lf 1080966173204283450) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 127550328660016) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107144219) (lf 1080971123422527516) (lf 945837291111677972) (lf 6107144219)) (node (lf 12953526455) (lf 756690507358601244) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218715) (lf 9298239996915272777818) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 909835989198389318) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509830169) (lf 1008923977362178134) (lf 990899676335603748) (lf 6509830169)) (node (lf 127008023109831) (lf 8264925063722461151272) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778560549) (lf 945860934504169484) (lf 6778560549) (lf 6778560549)) (node (lf 3260685) (lf 666607515668217864) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 747672308961034248) (lf 1204359)) (node (lf 1315106069458231330) (lf 837748699420622864) (lf 1098999263142838308) (lf 1315106069458231330)) (node (lf 12175328519692063694914) (lf 963862687287787560) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781927) (lf 105013293056020) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3342667) (lf 8559955859918876213260) (lf 11476787339)) (node (lf 129204361732267) (lf 8855391997673941401616) (lf 1062957271447273520) (lf 129204361732267)) (node (lf 118211795902611) (lf 8855392014166615818286) (lf 118211795902611) (lf 118211795902611)) (node (lf 7449960527) (lf 882796792805621798) (lf 7449960527) (lf 7449960527))) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 9003074034455920082956) (lf 82814444134824463330082835)) (node (lf 12416606357) (lf 1080963973643681816) (lf 1044946171204288572) (lf 12416606357)) (node (lf 6510272537) (lf 1008911877701107776) (lf 6510272537) (lf 6510272537)) (node (lf 8121147479) (lf 882806688410271800) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237020685) (lf 123158389948512) (lf 8117513229723985657876) (lf 51129237020685)) (node (lf 68723839311901) (lf 7822239228152575868956) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843423) (lf 105012487651336) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 1044946171204460618) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 1098953083654111240) (lf 2483200005)) (node (lf 127005875314855) (lf 8264843985735028801552) (lf 882796790993616934) (lf 127005875314855)) (node (lf 13624713357) (lf 1008906383632629814) (lf 13624713357) (lf 13624713357)) (node (lf 128108541542568) (lf 1004423673115541524) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9731940485) (lf 3277149) (lf 747674507984289804) (lf 9731940485)) (node (lf 129753983303820) (lf 819740897712504856) (lf 828760191998033970) (lf 129753983303820)) (node (lf 51132995624981) (lf 8855301946572114755638) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926084186161) (lf 882798991828877354) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10182981044251920580612) (lf 107213658325016) (lf 8117315071340380995604) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 954876376337989656) (lf 9002956971651933814852) (lf 93696104730989123407855638)) (node (lf 67626206978131) (lf 8265123242996786741326) (lf 67626206978131) (lf 67626206978131)) (node (lf 8121131065) (lf 122609640030268) (lf 8121131065) (lf 8121131065))) (node (node (lf 990879889489035404) (lf 878307492936286266) (lf 909820588183601188) (lf 990879889489035404)) (node (lf 35738222010417) (lf 8265069172313467502620) (lf 35738222010417) (lf 35738222010417)) (node (lf 942187) (lf 1044940126038065160) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 1062964968028889170) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 1062924286098374664) (lf 11208302727)) (node (lf 57727649128487) (lf 927836090902626320) (lf 7305793452179133595690) (lf 57727649128487)) (node (lf 43435743043599) (lf 1008919577772163150) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250187) (lf 122607492284452) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3342691) (lf 7453313345080875483148) (lf 5301985295)) (node (lf 1071961176664260750) (lf 954855485616750616) (lf 8560172056890246201400) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 8855301948771138011194) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986896979) (lf 107756703440944) (lf 7986896979) (lf 7986896979))) (node (node (lf 14429642899) (lf 13087211544) (lf 1098959680723877908) (lf 14429642899)) (node (lf 35737953558569) (lf 1080987063388209176) (lf 8117513259410799607882) (lf 35737953558569)) (node (lf 51133398294557) (lf 9298167936022699835476) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 990899682979577924) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826971) (lf 1135014321366990912) (lf 891813885987192868) (lf 1826971)) (node (lf 1630403) (lf 1080949680529866780) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 105012756086796) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 1099008059235991647) (lf 3162371) (lf 3162371)))) (node (node (node (lf 756683911430455428) (lf 3178821) (lf 8707809033486695284744) (lf 756683911430455428)) (node (lf 128105521160359) (lf 8264961079325340647440) (lf 945857082320945200) (lf 128105521160359)) (node (lf 1974417) (lf 138550008840312) (lf 1974417) (lf 1974417)) (node (lf 139104127639725) (lf 120952655151140) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10035244958226898321416) (lf 3228021) (lf 8707745985290935238668) (lf 10035244958226898321416)) (node (lf 11216124835161333628944) (lf 11543707672) (lf 8707854095871248138296) (lf 11216124835161333628944)) (node (lf 7986667591) (lf 7896134310629814681664) (lf 7986667591) (lf 7986667591)) (node (lf 68727597867093) (lf 129757338239024) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537361547) (lf 878301994170105896) (lf 7305793440084505690132) (lf 10537361547)) (node (lf 105565532897448) (lf 927836091707932700) (lf 105565532897448) (lf 105565532897448)) (node (lf 16980353243) (lf 1135030259722158176) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 945864779774967878) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87046201075363972785569808) (lf 1135024766928781398) (lf 909835981346619428) (lf 87046201075363972785569808)) (node (lf 1035945575395639430) (lf 819747499211669544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 1044940126306500620) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 8117233999950018412552) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p34324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e9e1db93a685bb0eec16e42e387760b8a236c5a508d90ab610c82ac8563086415842af84320aba2a5c5a10a9510c61f0843086ab0ee41aa435987720d621adc3b906b50e4e1db839287230edc1c8424d842e0932124c2170491093e10b824e8567086415944af87c612ba254c3e30951091e10b824687ff0f7c1ff45118b461442287c5a30a1d14362d1850c86a70ee41a9435787720d5a9bfc0e726fd4e161db9384863b086c18e42b584320ad21fec3df07f90fe61ef83f887f70f7c1fd44ad87c612b2284c5a30a11142e2d1850a87970ed41e543c9876a0f222d8c59f0b61154e2d085528a9f16842a7454d8b4215322a8c5a10aa110061ef8400894f0f8c25354478432511a2efc5df28cd524e1019426a777168c9dd53d187724f4233ac2170ce9524648a89130ef5523e47e870685bf091c126861b05bd207e40f81cc907f242441f485d92122172a46c6ab0da9522e10183cea9132034481440180d61884200548781d6039c01650d1a2b24a340ce90d0a90b12dc26884cd2301520e1dd80e5275d52060ba81a6a8ff131499e547d8bf218fa40dc87d103551ee0bc874d090e150aa3cc75507250fb602483eca8ef185c31f45178a6214a428b8b5297fb1a9c35285e095af51dc5fe8adb06c62b5a5fec36f06d22ff2a3bc37106ce0db458b54758c2e18eaa39d18909724cfaa31d1a9268a130c9b54bff97fe518aa34d469171151c60bf80b9036951be3e886890f154ac6950915f09864ac2a36cb3b07322caaa35c3e10cc61782a34cc590732312aa33c5d1004609321cac3b707295196324808f0b820a5c46f884990de21225ffd46506d60d845ff5465981a0d94660546396422b9c1af8b3aa8c3049c256545f8036008c03f545da8b2516e02f824c894f16842d184a6a8b3187c30d87b8a8af0a6c1c94309842a0c22a2ac2ef192512ae1f181270955514e3aa8394a7ef1f449fb43cd8faa0f32a28c3e309551fc646287f0a89f0f7c30a83fca89b085c30b8248a7431b1c425d3a11095512e06982d4872f0edc1cb5449830206eaa23c66301460aca170c3bb05c151161da82030791510e16e94418d661abc2f0543f8426023c14c543da29e05ac818543b8f7e1dea9cdc3d90c9e4e6ca1b5439807a50d2a1bc213012a0a62a1ac5ef07d122164628884a8674edc09f480d918a2032842c3710e0d203e437880ea0f741ec84284c120d14e1e3109386a86317e430b9402a85f0ed43ed820b079950b63ea878ea8571f6c10583cea8531a741d982ef01a60b4aa13c7d5079d50963e183c2a847165c3e585aaa843081c1e7541f8bda00d49e748e18bda2382a0ec8411055506e0b584d1027d506604a829690a72434429541785d20bcc53651fba3f617d42f8934aa3f747ec2f691fca82b09a412e91b4a827472c12b922aa82304c4257433f87620cfa9fdc3ad27f5503e1a29386863300b49c5831906ad503648f884aa817165c2d581a52813232440ac9151029501e3639405a7422282a01c7510e9e1782125c21704954e1e10b938687a30ed41e854018d3a0ba436344a18eae12842a753ff8b2e07f49fd85ab27fb21e4467c8d1119d4fee0fe83c683930ec4114869d05aa07241a053f9876e1d749fbc6a50f714fd62cf85870b614fce07281bf840e04320dec1bd039e06fa111c5eb04451fb6416890f0fd94fc60848082a7df1f443c453ed8ce24fae473882ea7d31dbc33953e784d626b29f2c5c111ca243446a53e38d7a19ba9f0c76f09ae1c2210fc20f043d4f3610793cca7bf191c33753dd8c9219ba9edc7710ce14f6606781ab035e079a9ebc67327ab2204473c90711cd4f4e3b887088fcb1f944808708a7a31cc40b28356a79f083c1124895912a243443f53cd807608929e5c19f01654f2600e801501014f1e44a890d1055088601e82130bee08829e2c01d002a4f0e0848080a78317cc02084d907d14efe262811702814ef62fa8224a7771cc40b2850ca77305049dbc831101723bc40553b5912a24343f953b3833e02d29d8c1d303a20b843d88358a75f1aac17053ad8ea6153a044c09b019d021e0448013010d19d630b827f0696019c12646718cea16d433853ab8c8e19ca9d4c1710e7e28ba9d3c75d07254e96091812103cd4e761dd82de8f27169435a846c8f231e443d08792907b0024001939c8fd71fac41e488f918a223a9d1c79f0d8e24749d0c91f11e14e7e47e8889921a22523f0c7e111112106486884091c31dc433948ad8fca22b23f1c7e311c1222e3f1888aa73b191c21148559132241c45548399072243c42a539b88464e663f48846a72f19cc44a890d11c94e563df86c6913b243c41c42db87760b6a3f4c7e91139210e41c890f108520de4868836a7270f741f6539190ae21164838844a71f23343ffc8f70ffd4e360af816300594e2e0b0815d00590f3e1da83cea713034c1758102a70f01ac126538584060f3a9c1c865123e24421e2c3ad07894e0603d807d00594dfe3d487a5053a0b7a289c52b0a52144c5aa537d83a207640dd537b83a6076c0dd49ad841e088249cc7a90f4206041ca49339266276449a82ef135124ce49989ad05d624e2499c2ed05ee24ca9bcc7a90f4e4dde031806703cd4dd617682f714f13f8e25a84c7233d3f867f18fe1006200d48464fe19fc63fc401d8fe09fc700cc01c803f1fc5) (ReplayFast.packedGroup 6 0x1542ab1c811114d33c63a5874919e155861bd83d12abf1e8c3d2954eaabb246c0d4555b903221a2a64c1750e9653240d4555992361deaaabc2f500e250d2aaac29d2739554e1d788650fce0e1c0aa830106ad55460bb8542aa9b08dc16e82db0f6255323f4c46508c618243f48424aa9f08dc170954d83c20d62aa5c49b27755526310806b07fd523e077948eaa8f1fec44355458d6a120aaa1c7af0f1d5506023941b005954fe2769392aa7b060c2bc81baa7fb07f49fe553b825200b2a9cc8b3119154de1e281a92a6b206443c54f981aa0402a79d4f905360f3c0e781d329e554ce3d694ccaa631f64a10552f82fa05fc9c0552d831a079aa76c17529d954ae0be817f005953b61ce94eca84f081ca135529830606ea40ec7ff1039549e47886c4aa4b18bc03a9464aa4705f40a381b8aa431e8c3d5878eaa3f19cca8ec7fb11d9546e39487b8aa331a8c23155178de21ee2a8ac2032a271f641e755118d460b4aa7ac18129e91fa63f48820aa1f0184040550d8eba0e5aa85c49b0a9e1eac28655098ea615dc3c755078fbe20ac9e7550582ea0e640d45503873e1f0c1e2550183da53ec350c39d0d4153fe06982eb020153f631b86d4a9f7159c3e085aaa9f30a6c3d087a5072e076ca6654f78b121e3aa7ac29b29e75334a78c7ad072d53be0ba94ed8e960e22a75c659055d53a63019392a9cf237c43954e580e6040a364c0d1038a1b22a71c66708b15386064814d036d510e3e594432929537e16d82e10d5e0acaa6ed40d0ff9536e9c58358a9b3037c23254d78ebe154a342c6850bc11a863a58175075e159c3e081f10b2e231c4648865102a237c1c48387034e06a43be877b27d2023c32486dd022a19bc472884110a6209414b83090e4a1a8446a54d581aa119420686c6a9a70bac06994d1878a52bc08054cb8d3a0bb4a6554cf81ca533614d939ca99752cc47d86c4a9931df448dc81b1235531e0bc874d0711531602f824aa987510c2d554c183061542a5fc69b08c552f603a81028a8b1d242a254bb90de2462a5cc5f128ce52de9f58672a81307c4a0454b5831a1d7c2a84795826e069a364c38905224e72361c6c90f2a1b0aa59c1ef29631f341e254af900221e2a56c7cf078952ae34687130f115026a4a940903514ff63e783c527fa16aaa54c5fb0c7d529e47186c6a94b1a6c1f8846491f721ec47d54a38b1616c2a50c1770e92121c2a1549f8b56527646788f8a937505408154998d564e72a47c6b5273951ee35182d4a8e740d4266903ea8cb040ca0a86c6a8bb22b444154579152523aa25c7490a85510e3be88df119150d69c78102a86309948ea48499092208aa12c20307a1506e02d805d03cd50662fc863aa82f073446b5415900623eaa09c0d50205502e8e585f323b14ffe2609152a7ef1aac16e53f190d6234a9f4c77b0bda1df29ecc04b27b14f9e109946486330ee418c42df842e0b7a9f0c3bb28854ef610b945ca76707c4a0541c985d207229d8d48528e54e6ea0a9412a71300cca0d4bff80724eca56bc5ed27c1249e2fa93d2924b17b49f44923875a4ffa490c59928f5247e3a893f6923b02549cd49158766512a489c3bb28ad243e56b8bfe921b0bd4a0b4909842e50c2483c3ad284924061ea943491ef193ca0c48f583aa4ec2477c03f277923462fa93ce8447083c11148c5808a4fc245bc5eb27cd0c1e10a8306843b083c10e43c7875a0f1a169c3b305a50a5610982948533084c14c429784260a5a213c3d9084d21f60fc93888b57165c2d5434187620d0211ac211046908c6108823084670844119422f842208ba16ac3b305a9108e1ec842286870ec41a1433d87620cf2149c21305250c2e10a830a87870eb41e143e987aa0fa224ac3db09290fd61eb83f489230f6c248449987b61262249c3db092515162cc854488c71674231481190fa204243dc87d10f521ae43e886a90c321f4430480390fa200a0e6c8d1039920664688818914b2344452486f91a222da400c8d1100120d643788348ff721bc3fd4011918a0042460c8c511811fe646287f8915f231445748e391ee23d2451c8f71145224e4848892823f245408f48df922a244a459c9151165219e48a886691ab247c46a47e7923e1f9a458c91f1161228648f88a090cb247c432485b923e216a0ffc8ef03fd05ee477817a91bb23bc48048bf91de22fa436c8ef10d9218e4778862917b241c45e4899920e2262428c90710a11fd648387f4909f243c4274825921a20923efc90d0fbd22a648688a88f3f248c3cf48db924e1e7a46cc9210f3d235e492879e91ab24743cf465191c619422e0c8db0b8120a646c85c0904f235c2e0482591aa1702411c8df0b81208646e85c083ff20a40ff41cd904a073240ec8230399204641381cc900b20840e647e7903a07320bdc81102f5047e402811e80231f9c00847df8fbe0042a4bc4670861089610785ed04490e1e1d7838687130ebc1c445438b32150a230c59d08c111962ce846488430f64210442587b2109220fc3d9083d125e1ed84969fc7133c7f15479876e51e21f6c3dd07d94eb62d093ac879b0ed41e6545b842e516aa35c21928d5514e1db9452a8c30f8ca30540f8c42503aa4ac1fb28454fee3e793faa86f193ca1b54118dee50429e0c3d52781519e2f893cca7eb08149fa44a18b4212829d7c3bb275d)) (q (ReplayFast.packedGroup 6 0xeec1da8269043a20bc428961d1baa043407c8a8314fa29b417f83850d3a2884548872106821f14ab7561d9ca2366401a8269043a20ac4208e9b2c36587474982bb0706587ea1b84431d45587674d961b1ca2366401a8269043a20bc47383b707760ed415b809b1d5e0ad42f896050b9a1714b0e96212c3e3002b10c66d0d7218eab0fc3b5073a1dd45b781b31d5158767288eaf1b3200d4134821d1062237474d87af0f520ed414283251d661e2c36e89270ee22cf42988d26ac370edc1da8c452bfa57b2b0cc4491d39584eb098e9aabfb0edc1dd95fcac2f316461e836915e158562238eaeac270efc74a561187720ed4a44cc5906c2310a842c3b7077653aa42cc6dd022a5224184885910a6203447e9085027d52261b28367027e5224383560f9d363a6475987af0f520ee41da8eaf0f161dc46618365167958362f293e2ac172494b04d51d0165581e04780b2ac0b0edc1dd86450c8e0ad40518ea2ac070e0ca1fc649287d58063fa882eabe7013caf955ff8bfa4e4aafec09b055957e641687e3105e239c2f586bd2bf157ee09f93b7044557e633785bb0c6557de01f813f276e26b2afac61507fd57ce301953eabe34f3c38395ef91ba20c2af6c3831d2557ae0279392abd3180c1f655e78dba1c1aaf2c2691d29578e2fe83ecabc31baca3055df87720eecaeec05f048d55fe34e957eabb70ebc3a588d4aaeb074c0ed9574abb31f340fc82f729a1575e10c821705b9545e37a9516abab1d2c3be5555805a521caaa55d3807e0872389c70d0e265102ae8d39d05c20a7c11d85e0ab9f1a7417786c6ab9b57342c18cdcab9b14cc67055cb8d160b0aa8cc0df2a3157263d187b10da9571e0618201037557163f689ac81c706343af854e81c30384071802cab7f52bc1e355bd82ea1d2c1c355bb8b121f4ca7cc6930f1d4e16397835aa6df1f042ac85aa965308142d8490b8b0616c2467c1fb29f1219e17094df0f4a4e1219ec567035102fe10380e5017e56fc9ce40bf867a031405f874388fa54b2097c86711b102fe19e95bb0a6a02fc0628ad2817f571410380e5067a5704add953b06ee0d7429a942726de2ca4ade8b010f9607c404d80a70ace2bb457f87210c5a02fc09787710e86242c46794faa9df4a94203929c965357140f885352a620a4419e80a7284e2d9c2b395c729e653bc59455c7aa62533629a8afca6df57140f882070a6a54c4072833d2b820b64053942726de2d945b387c70ace532459494cd15f94dbe19e80c52b8a0cf4add85352a62509c320844f26de18b457f536f9602159c226936eab8b14d419e80c3018a2aea910d2b9210e09a49104c1b8ace306aa9dc2070791549e13691d4a9df05d41ce94eea9930e74a64412f840e0f3c07283b5025e05cc0d48815119216aaa77d52729dd4de69bc953b23ce09a4941553b84ee09c48e35379a062413c135900a825f177c3d387a126f2079c126953b025d570e9c5802d061e0d5aae0c2e12b7f1e941e755bd818a0cf240bc8e3102d56ee10395b0ab7315842af8d5e867b081c19e95b186fa0f22acdc47307f9565eadb85372b610d061b481570e420d0219ec207067a0f22679d5a716c10cf619e93f328421f6407287a505c21f6c3dd82072b36509c679553b84320a9ca9d839499e70ddca2d85cf0c82017c1488085002e011ca9694f305860c74333844b065a565c37d95b90a7233cc6bf8bdb0e960e740ba838927061de2adccacd16c22d8c5718b27073a18c499090f5033e45eaadbd5a716c256ae2908b52ab4f148c29c8d6aaa5b31dc29c8afa867b4fcca1080e50f4a0b8402f82270f4e1e843d187bb040e566ca1383b52b4e04ac1e483772b420214a2d9387002a011cacb85c30b9a173cad5833d095e059ca96433d86ba143c0aa81d9072a0c04190833d2aa314d4299852716a10cf624284f90936155429a833d0b56232e0f895b4867b232c463885d11620cf458d8abf16461d24aa855ab85660c74161832d0cce1c6cad2849b0a6a14ccada8b2b2b262da40f8874b2b5556d629a8533159d569e9f9942101ca081ca1395a698e756d4639855b171556d62ac8567170556ce299851b1ace15646b755a7ab4e0f22ad2c5352b4956c628d8af6ab5f059428855a78f4a0b8402f8085008e005cad087d906ee516c2e185cd0b9e569c34a844b29e60c7419684f10e3556b62ac8ad0ab570e74a6155a98e92530aad3c2c32b455696299851b16a9568e29a853315fd565e0238015288a06f4acb83770896516c161812f8b9a0aca095c12f0256079aad0c0490109567e24d8508ab3b005400e8084ab374e7416d87a50d660f441be837728b556662b08424ab2f06040da559583020e5aac9cb690ab22d6aabbc59129c255dc01655918712563e4338872a95b07f4a56558d90ca0e22ac5c5930f1d556e0fc94290f9a503443883c6aa4f556c0d4464391aa549a320c6410b86190aac4d38f02011c9e0ad8727039a217c19f558781d60904170481d903a0402ac2c49b0a1955a635a9568ab0707841ad55818e921df2abfc2ef0d8955f60238080aaf7228c4665579819a5122abbc17d028e06daabac0cd036955ce0b2850eaae30bd45f7556f90c2236aa61c7c1298555b6a4382e0aacf559c24d87ab0a9d55ae1f183e10a9955a607782e0aacf126c2a6850d085a4e32ab2c42d0316) (ReplayFast.packedGroup 6 0x17dc02195ed28ce02444158833105e22243fc88e7084a02cc05786730cde05dc0f782f7073e540c4eed535034d114e75983252c263a621c2c0912c590b2616483851d66135c26c96271d510e1616484b12c4a394401f838508a63aa426a8e9d0c060fb44ee8833101a04e40cf84491ba93a4e03083fe9b330254327842488a70b242679626870b0b24728803f026e132c2678ea91d3a0e1422988331baa10ec3fc8ea3139f024405942c9ac4a0b24754838510622374728803f106620340a089cf1d263acc6cc8eaf2bda20bc47380d71d360e7c3394e9381ae583c384839f1d353666728803f2c4a0b2475483851066203409f81411056214c06b83b70f0e05b474c83211d363a5c1cc839f061633b437284dd1d4d361636b830a939f394416489cf1d510e16728803f139e4f3a164ce51041e0b2475988ef1ca2589401f838485935894728803f059227741c2c833101a0e140a049dd9b323944af295d28593394401f82c91d3a17dc4ee8833279d277672885f7007e10fe44283e8859315540f187af03ba1ecc30183ed0e2e1384753854f0a1a0e14b128e51007e0504404880b117a20c41648ea30a7a56cc2b642c99ca210fc21e8dd528ce3aba06bc0d71d35064e0b6813e81b701849e140d79ca2036c75585eb13ba00fc9e788330ff204d41db81d503ba0eec1da80d71d2e064c6ea81b5033a2e941c18e930592196415a808b01650b261da89dd026a07540ee8193036a37540ce82c316f9064e06b8e971ca2036c75585eb13ba00fc9e7882f11ce0edc1dd961b03260e0c74982b701360ad47578e950c8a4f8a0c9c9dd01ae3a5c0c98eb31ca2036c75585eb007e4f3c418886d1056214cb1283b7076a0c2c1d086e503423a9c75484dd19b604dc59240d783263acc06d8eab1ca20edc1da83212c3e3a64753826f1b0a035c1644d859ca2036c75581931d660c8474c85eb13ba00fc9e78833101a589409a81d503ba0ee41da8dd5036a06745cd81390e4f0da45dc40d79ca2036c75585eb13ba00fc9e78833101a589406b8141098612fc74e84531d51035e0c98eb31ca2036c75585eb13ba00fc9e7883303420e7475480d70986114c74e42c9850e30020c9ce5101b63aac2f589dd007e4f3c41888dd1066203441588a92c4a04d46c283b707560ee41dd83b50df6583c197832d06ba0c04b0f8ea7277e131424a819d0326066438489271baa0e747578c45196a321c15b87271d260b2474a49dd81b63aac70989dd064a3acc39d9628ac5b20cc3fc80b2ac53394406d8eab0bd658a4128821f1062237441987f91c2627741928eb32c1e0c7c74b8e9b076e0eec1da8ce118b21c0c1c1839d0ee23a4c7578659056e58b2b14d62913b958b615a8dd5011600ec059562b90622374381562987720ed41bf49dd87720ed474c89dd121d32ee1dc83bb076a320e64183691609277606d8286870b068474d40db870a036a4e7c5f71d3a17c42288eae870b39442f88eaf0bee111c74e40db9ca20e1401f93cf106620c443696291d6658ac06b962d01b60ea474d40db9ca200fc9e7882f11ce3a6c0d08ea90f0e3abcaf6867281af2034b128e51007e083c6c283b707560ee41dd83b5027e05040f580db19b6322c65d89cf02ea055c68680d70681036e4068e51007e58940a0813f03d6083c6c283b707560ee41dd83b50e2e349c4ee8ce3198632541a0817502ae035e42f81cd01b6035c008562b8ec658acb16c3852c523accb188e9d096217ec728803f279e20cc3fc83b707761c6c9c985d5002a013415a8dd52c5a581c7495631896217ec2618ea72c5f1bac38d562d9baa58bc1c2562bac523acc7288385007e4f3c4198885101a589409f81412c5a58aab17c19d1d3558b60f187b3076a58b426e850d0a7234562918d14ac5b0edc1da8cdb073a3a6ab15c3851ca200fc754819f1baa0fa4b0c56299ca20e1401f93cf10622374b0796291d52135c38487731d3558a67288385007e4f3c41988852782589e2228e9cac1f1b74b078e96ac4b045c08a8ea71d2e587e1db83b92c3b04c437b831cac1f0edc1dc86d70db60c740988ea6870b0e147095605ac1e330a1c2ce51076e0ee41c28e97063e0c8c0928e991d660c742fa86d72c0a5874b0f93cf10622374b10c73f0e0d587e728803b0086375422a8e9cac3b0edc1dc8125063a1bdc7538323096e3acab02c3851d2e0edc1dc8125063a1b5c72883231d6617d418f8e991d361ebc3d483b51d5e1e2c3b88cc32c0a20c446e87032c1f0da459e56059ca23acc2fa960f043d57b632496051d250e161c283b9076a57b4141837eac07239c33655ed9d2a3944af68eaf0be23a6c74c8267043e20ac417884111ce580cb0d82bb2c0a19cc3ba844d1d51580e74a95ed1d5e3a6c72883b707760ed46ea82c30076580c6188c451d265884b0282ef2c3957b674d8e51076e0eecaf6961f056e19646ea8e95056a00ec045962710661fe4b1256279ca24f3c10e85f504ce3acc1928e98ac4b394401d80b30346112c7545623ac0202bab0fce9b2bda394474983830572115474e85f700864f3c41588412c3d57b61db83b5188a4214af64385870a3a52b10ce510be2519cb028833105e1fe447380b5073a19cab0ece5128ce20bc473956f8be219ba536cd2306d232fa1c2ce511b3200d474d8d85076e07941d581d50772))) (q (q (ReplayFast.packedGroup 6 0x513430b828104fe0944127801300a60bfc52d8e6d1b2a39847068ea902d2594c6d087ef101604fc6d596571ccd36ae25895fe9b4301e4203964d19e711247334a5b85fe035c1dc83bb0c2e093c029944d04a209fc1408e511b56296c2fb821d106633cc7128d8f1bda3872679c0d705fe0ee41dd944d14b617d467985f10bee16e41408dab041e185c127801f00a60944728882b10663c646d08da71b8a1f7c22a843d1b1602446d74f199bda3dc4b2e8f6a99e70ee41dd944d04fe0a046798da294b70ee406b83bb289a0a0417f8dab04a2296c4d64dab807e3aa46c74a5b94b60bfc06b83b90776185c127801f0026513413f8281106620344428f191b1e00fc6d54da1822a045cb2c8da09b5737242fd8d8f1b463cd46d39393096213846da816d1b553cd66c783e9098659641934f19906622143f882ff01ae0ee41dd8617049e014ca2682511ca23aa46798f1907d2101c715816909aa59142268f829e33035c17f8a5b10661fc467983b907765134754882f11ce185c127805304a239446f68f711dc23894b2e85fb02d23dac03c80f90c7237a435c84390cde191c7a94ded8fe205c420584492c8601e26d5c117027d33ce1dc83bb289a09fc728840b1e41296e17f83b901ae0eeca26825114b63aa44d682ff14b620cc4428cf301ae39449e084071c5533ce6798f1914b533ce22285fd0df60ee406b83bb289a09fc17f8617049e004c195961f09e64e4a52dc2ff01ae0ee41dd944d04a20a046c7803f135a20cc44293c119e6369a17fc3b901ae0eeca2682811ca237b417f8dab1b4d0bfe17f8a5b0bea0ee406b83bb289a094401a89ad14b600d46f682ff0bea1bec06b83b90776513413f8e511066221478c83e90982591a78cc82f11ce20cc3fc80350bea3b8478c8de901f259440574f19889e10e42268f6b1ea63d7c783c76f275537b617f8ded19e71ecc1dc80d70776513413f81e30502394428785fd0c2e368c39f95a50c7211ec6794ded8772035c1dd944d04fe0bfc0ea82811ca20794224810d1bd93a763b784529bdb102c7908ee71d3a37b252dc0d707720eeca2682811ca239b42058d9485ff0bfc2248a5a9b3b1dd42294a5b8772035c1dd8617049e004c17f85fd14b654fc7804a5b8772035c1dd944d050207940ea810d04fe185c127801d14b63c645be83b91b3a296675c82eb14320d8452c4eb987720eec5758361185936761da8d9c94b70ee41dd944d050207940ea810d04fe185c127801d076a2df46ea8a5b174a0efc6ced61115e12e9679683231e0d296e1db8ba5077e368c6f18eb901f20e0c52d4ba5876e0ed46228af107063ae40b88d9c96fb0edc1dd964885ff0bfc06b83b90776185c127801d289a094413f8281076e399c6d38f1d1dc23dc401a83231e1208744198831105e1fe443688e71e5e0efc79a8f912c922e945be4f91876e0ed46ea8c4507063af25d2cba50746113c2268f6b0eea3d7a5d2c3b707760e0c1ce8ebd056a0adc3228f6b0be219ca5bec3b707760ed45be8ba5171e03141c18a391d7a0bbc15a82b70c8a55bc7b54f3581ae064479a83a11bd20e0c066965e9e6b03e4b2880b085ff0ee406b83bb289a0a0472882ff1e6a372217fc3b901ae0eeca2682811ca236ac1dc80d7077651341408f912caa17dc12896652cce26b4419882f11ce21443f885fb0c2e093c029827f1ca2101c7908ee705fe18e4b2286b9087219bcb34c6471eed599e1dc80d7077651341408e511b8a101c7c656658bf6035c30b9640acab0ee4b2a80d6acc739547578e729f23010c01b8d9485ff0bfc1dc83bb289a0a047288dab880636aa17fce5105fe3cd62038f9085ff0ee41dd8617289a094472885fb080e01cc31c86b91e6a0efc17f56618baa0ad2b2fcdd51d7959762fd9640acb7045cb2cc3b70772587c18e86ed1f81595e1dc9655877651341408e511cda101c6ca5653822a045c72e961f1cf1594604780912c9f3af47578f52ac9b395c07c8dd0ac9717e431c564985860ae432c82b4ac8f0ca4b0f84071ef9591603c84072c873b9c07c8decac831b4431c561187720ed4b08963f86d20dbc61e563d880a104c6d54dd5876e0ee41dd82af1baa0ab242ec85d0bd617a4733485d9eca17dc741480590ba2012b1dcbe505d62fa2b1cc2691df158de1db83b92c6b049418e5633821255f2b18c2f705de322ab14c1b302a5589e127805f051d58962ff961b8f0e1c6ab0cc8dd0e0d58566e4873d1b45584e09384e528a1583e13e95dea7874f0c3248eaf1d8557ee35e8ee0abdb1af472b55e5856a0aeaad9c09b056954d604780aea78739442028f76a75339441dc83bb0c0e1824127805f1b553ace32380431ca24f3c41788e70cde101435e8ee69d5f0edc1dd8eab8cc6028c15a4ad7abde2b5a754c03500663832753c5371ac93a8e28f8d729d3b03e49d44e9b943a0d8c5104e99822a57ea74ac8af106539461dc83bb1c271884035824e9bab173400e824e88a717c49e782c9a7d64eaa06bc0d71d3a3a547548e510592375401d8453105620cc41788890ff2239c22384331d5e3a8c2f895ed27560244acc80b288a739441648dd501ae3a74a3396148593586406bce951d520b2470980d71d32134c2294e999ca23a5e02185f707d2221c41a93ce9d2b155416480d71ca21114225844d086a3a747578dd51d46) (ReplayFast.packedGroup 6 0x3acc4d6882b108208441488d889d67035c12983b907760ed4afe8ebd058e295c5f28c31185a30e41b18f1d0506369c0398aea974b218406b96370baa0c7c5d28de91e3a095410f882b10823aa475e8f2f1d663b847548ebd01ae08446c4c2c7057623dc6c44eb381ae0eec1da8ee11d5f0b1c1df8c309bdb094c12a8eda974b010c18f83232c3e035c5d28df71c12378c2608e50974b0c7cb1b85c70baa173c09283232c3e0c046f68ea91d5e2e92581c36306de2c0a757c043087e234265dc0d7077e0b1c65d4ba58086035c7ec8ba51e963b6412a89ad105e214431c86b91e020efc16382fa9d530edc1dd95b29ca309546e44ded809612c46f684b10096130426996291f5d37b67e084bb2c523f426e4c43f13593716142890e9b430a1431f4861ac3e035c12c88610086368419196370dae0c7c111883111ba37146f684131b6a3724b0a84c10e0d37166fb8e091b8a378a6f6c62501ae089c1438daa9bab0184b194dc5898236be39e87069b5704240434da190c236846e68dab0826363a6d5c045080a036c7154da190c2010c06b8259044620cc44293c101ae189411383b70772368470486ed08260c746c58017003e0c8414380849b43010c06b82590446587c6d096591f82005c00f83211b56104c6da4dab8c4a035c1138109050e020a6d0c833110a130c1f4443f887e20ca6c4c4431ea5218606b8259043e37a4418882d11ba1f8c2278f6b2bf63dac06b860b04b2189411387b70f520ed431988611ee20c847978f1d0daa3b8414383bf181533ce1638ee098a70edc1dd86592b652186b0f8f590e7a1b6c78e831f1e5e389426289268fdf024429e84248dbf173c12746bf804a0c7235dc835043d0d0e10f82ffa7d619ba06bc34308921aec67982ff0bd6035c72886bf0fde26b436f882f1dce239cb0686490c8e3b0c7578f768fdf0bfc67980d704a209ac13888608dbf102417f46bf8d7e381406b83430d7633cc17f85eb1df609ac4d688330ff210cc2228fa31f96024405780b301e603e40cf8dc51f22392235fc44706870bfc06b8e51068601bc3f78dae86871aec67982ff0bd64f3c35f86bb19e60bfc2f580d71ca20ee41dd8833105e2214473834307d258f4202805f1dce093c2e786df1f1a583475993c28dbf12c406b8e510f5e077421b844b0aa23e0c25d84d51efa51847154343905e239c41987f901ae37a46d3965100be02bc0598ee101e60d0c2258f5f033e55f471246bf8d7633cc17f85eb01ae1afc36f8da72bbe094477089ad105e239c22783428dbf0bfc06b8e511b551afe3f786bb19e60bfc2f580d70d7e1b7c4d6825104d62186aef8d9e8dbf33cc17f85eb01ae394441788e7080a3b9c21c966927c51afe17f80d71ca210142278f8c8d771aec679803b0086111c2278de88d77035c17f8cf30076010c2f586bf2bbe094410f86bb1bbe112477046bf99e600d401d804305fe3aa46c546bb99e600ec02182ff105e239c1a184491e3238121a1ccf305fe17ac7b593e30c92191cb2742ff99e60bfc1a18f35008600ec7b284491bfd0d0e06b83b9077637b402f824f0c0e33cc17f8dd51faa17c41078da11ca23e241eb95df04a2087c4158825105e239c33987471df219bc35d86bf0b9e1734b078f291b12078c1db83ab0f660ed478a961f063a14447da80250dbe0ad446d886105763d141df8c53187a056c1a14f3585fe37547ea8da119e617c406b8ded2bbe094410f882f11ce19cc3b18833101a0ee41dd805f049e181c1078e511f120f5c41588250b9e170cb078f2903c61ecc36e86e51fb23ed428796130e3639042588115032537566ea8cf305fe010c01d8f6508aa37fa6eac0d71bda577c12882ff19e608746ea844f1bfd375617f8dd51daa023c679803b105620cc44487f9110a02cc2238437089621747b28f9d1f8a0fa4327855f0849375606b83b9077637b402f824f0b9a0bfcaef825119e60edc6ea82b5056e3d140458dff0076087441987f9016639760d1844b1f8937b617f8dbf2742112417f8ded1faa36fc17f87ef1e6937b617f8dff19e636fc01a85f11b4237b47ce80911cba20ac419882f11121fe44738425016619cc2b08fc5088a4e863f78f649cbb519c6794ded85fe36846798dff0be236fc01a8eaf1daa37b4b1c89ac9bdb023c4158833105e21043fc88e7052e02bc33786730d3a03e43df93a11229368632486471daa3abc7ce4cf385fe3a0c6f68cf30c92191cb314cf381ae54fc1dc83bb00be093c2e78da119e6374401c8e0d2c6e397401e8e670b8637b472b806f2752179400480072c1a239441286dd07da13b4747553f99e636846ca80311ba13c66b0686490c8e37ca754c0d71ca211246d74ded85fe035c7288e831cda37b42028ea89bdb36847448dd1007a37b2754ce6708aa3a226d0cea919e736846794df39bb63abc6f94ea99d520bfc3db87a907760ed47418dd11d121794a9f8e550c920af436a8e570d7a30dc62b866f05d63c64475553f85fe3a0caf68da11cce0bfc74180d71ca239b47578e730c8e111473e80910bca19bc47587f9015e02cc079819f081a38346ca8f9180be55f279ac4471ec93c663fc95349d5336846f6c4471ccd36be6d38dab881a3d326d0c2ff01ae394474184051cd9296e17782f716091fbe17f80d71ca2104c2038f8885ff035c72883b90776)) (q (ReplayFast.packedGroup 6 0x37340da80430bee04549e7882b106620c4417883510a6203443688e7064e0cb40cc830b0dae024c70285ff2c4a1c6c6fd876303420e9a049c853022a0c2c36b85bf060e21041ea8d8301ae08441db83bb0126376c6f993ab0cde1d8c38d85c50bf60ad46ff808b0c561f7c1158c88833304541ea83b907760ed41c18ddb1be608b40a084c309aa37dc6fd86eb2c4a38149d5839b171e06645cd422d870637cc6ed811507aa0ee41dd83b503420e741cc8dfb275638143c38cc3192a0666182817b81ae08441db83bb045a08ac41187df0c8a022c15a41199b6a16e40bd8e25007e3c246c38327065a0e8c3368f6b0be24f3c4158833106220bc4208853101a239c0498d8b1d79024e436835d022a035c1d583830c9206641858307052a0a643b687690dc20cec16382d1059e024c46b8de3039a07ac08c466d98a617fc75e83831dc2045406b82532ba620ac4298d850e350e8e71280d7076e07540ee83bb0ec60e8c7b58c530f0e3af47af81b9070606846798b8c874700fc6c385f1279e20ac418882f1082214c43688e70332203c75e4199822a035c1d583830c920a5414c830b07460e9c183866d05a20b3c04986e10dc61f340cc833b282d05ee196817b1c36010c2fb93cf1066221426783e882f7010c2fb93cf105e239c415885310823a5c267817b1c2a314c7548e490c8a17142ea8dd082f70e0c0bd8295052616fc1d0c00f061505ee6e280d682330e0c43683a103ea1f0c1e3887910e2073446a811901261d240bd4de3876e0ed409c839f1649374633987630e3537161638e169b6b399c6da8dd09b7f23744744db58822100c6ca8e6d01b7011406d4c4d873e31326d0c12702a5362e7548d898b8a32ee2ea871a99171924339480f9d52191433945e38a4612522dec2310b7a0c222dcc3b70772587c2f185b91cce374473c8cbb1d1e0c8c37683211c1a0c747308e631c82130c00b801f101e39546c48e5701ae0edc1dd83b5058e0efc6438c8b171e0e7438b8c949b1338347308e63101e39546c48e611c1a035c1dd83b51b16395c16383bf1609362e0b480811b29362606088611cad203e02083b7076a314c7548e891cae19141df83e9110e220440788e7028219cc0d0839d1cfa573466d4cbb8bc616e46e8961f1cf2399c65d96371c1a362472a8c531cc6362c7444d898bc6399c2dc8dd1197658dc70683b707720c74087961f1cf2130436d8d891b6a3a247598e629977587c73c84c10db617547548e551b423a2465d8db588ae110c73e8e73012a193c29e849710aa109265dc5d51d523954b0f8e7909821b6c00296531c1a0c7c7308e631b6a220c46e8cba9b6b36d473c4cbb8e0e32ec72b4da18baa3aa472a86492c3e39e426086db1cc61dc438488ff11ce23826c7c2c71db9362e7598d899e2a240a5d2c8370465218606b83bb076a3aba2dcc5e30b7217cc73345b98bc6587c1db83b91cce3a3c376831d0646043c73c8e0d098601042f485ef0b6e16e406b8211076e0ee43768321063a007c7418dd11d1239846298e550326201c454849509f6110c73980950fbe0164afa8e6c8bc7587c06b88610bc617dc2fa85f11eb23dc47b5832106461bb478e8e2504aa00fc72095d3106620340c984b1097e586c7af4861ac3e035c1db83b910c22e946c480431b1e36846fb8dcd022e130c6df8e090dda0c8418e8de3002e007c12a89ad1066203409f81690102362a6dfcd89174a21846c78da11b9a587c6fb80431c56035c1298dde9b43035c6d08dc51b7e37b41298ef89bdb010c78c4dbfac3e3ed426181170086035c1db83b91fb21bb4190831d1e52005c00f8255135a20cc406813f02d202046df4dc58086587c06b8dc50962130c26a84d91f823ebc2fd86ed06421c6c79287630f0e09544d68fbd105e239c33986450c923aa47664dc59b8a37b46e4c0431b9137b66f680d69c9f0fa471bd3d50cdd37161dc83b506fe010c6e24e1d84ae26b26e2c2511b913686b0f8e371b4238741908e4f0982385c02180d704a637226d0d61f1c6e010c06b8255135a20cc4428da11c9e36d626083e89b430edc1dc86ed063a005c00f835d01ae089c1dc83b5121e02041424d8f974a363c6d08dcd06ba035c11383b9076a04246e24da181ae363c12a80f31b12010cb0f89ad10661fc476c8da11ca2130c0848db49ca3035c0218e509c83043cb2d4da181ae010c12a89ad10662034b0f8df7022e130c0c94d8f9b12010c5d288612c3e3bbc6c78df71b9a378c71583211c11363e021961f1b1e04246d08e411e3326b44198f15910a4f02720c3210086587c7e084c31b91368602180d7044e3ca47928da31c563cb420385fb1e4218546d04e2b9e3226b26c7ce411c3a38ac0848d8e9c57587c71b83211c9e1b6c2608043080e38ac30a8f011c9226b441888dd124e387a780c5f92c813bbe06b82531c2e035c1298eef1e020c8476d4eef81ae094c021961f279e3c647774d89974a2184b0f80d71eca37a47ac8e25007e362478a8f19135a3cd61298ee09e331b6c2628117105620cc41888a9101a237424a813f0a4a1c1a78ac0f3007e035c7b883211e3a09544d688330fe23b640848da69db301540b480789b1300fc06b8ee104a626b441788e71b123af46298ea91e5e3dac3228ec38ce61dd42268f5e9d67131436d93d29b13035c7708253007e) (q (ReplayFast.packedGroup 6 0x182603f8415081236cc7288f7a8c03168c2d2860b0c123a942008f7a8a8f558c231453f8b46169430586091d4210047a843f387ae036403f84a71eae3dd439d853f1d420fcc246c59f0b4616846b38d730a3e2d6a1f9c60b04221cec26485e707b214f47ae83f3091a1b5c2a3453f8b46169420084091ea1129e207807e891b167c2d185a50836351c69d851f1c3d0fce2d185a11bb10f5e03f8415081236f47288f868333013c08cc6012725036603f8199094e0f5c5e581191f663d8c25a819900fe0f5c5e580d902323d8c01e85e901220fa443f83f3094e3ecc1ec848d023a0c8c789448d80fe1f7c24684051f0d123602985a30b4a0fea1f9c20f1d01046608c84b3094e131c7ae411981b2024425381190a7a3d742f4803d07d2221c3fd80b303463cfa10ac6590d2904662d080a703ae077c08c81bb178504660538b8308b103662538f971f363d5c2f4803d09760fa443f88a918c2036408c821481b33e6c2538f9709763e9c01e85e907d221fc1ed859f0b46169429f8b811a9e34b44f8848b091a03646ac8f7b0c120fcc41287df0d3e023c23188a50ca135662d185a507f601842098db297033e6c05381d703be15642ad8b8103762f225c0c0a703ae077c34981bb1701318605394e29797180caf54b838b3e16845c18d5518c2159c3498d589707167c2d085650ad231bc3498d7487af129c05381d703be38fc71a81b71c7614f42cf85a107ae31845c1856518dd0f5e29e8bcb1c9a179432387ef111223941eb4bcb9796167c2d08bc317a2158c3498bd6833301fc0cc8e3f1c6a0244708803b16a620cc3fc80b31797068c7114b538bd64f32404c53d02310f5e9f18e18842b0c8c788419989ca13b4258807f033239ac7408e7b1cee17a401e83e90a7a21fc45481190646397a0ccc07f096213b427280a70b46075c0ef85a1037606647ae8f571ec63ccc29e81a31ce62f2a0ccc03b0bd60fa42f58887106a066206ed6072a8e240203fc07f1c563da203fc44901ba01fc2708fb916a613b4722816b1b8639447c584fd09ce3f242cf85a303ae077c70181b7033e14d45e640dd80fe38ac7b486031cfa01fc7158f690c062d4c0b583ed1b8501fe03f8e4108923da203fce411ed2392470180dd1d4601fc2198fa080ff01fc2228fc880ff02447288f8b07ae01241ee8b530b46168429e8fb9282239b478b8e45042a045401c819f02da0504795880710121f7c3fa805300b202b475680f304fa01fa06ec0dd1f4239042198f6881bb370c7208f6901ba3f245a98ea302d614f47228e6d1f71037672080dc9c933f7472484d11c8939267ee8e6d096e3ee2720cfdd1c8212c47244e419c82010c7434e419fba17cc1f48887106a3902751cb530b3e168c2d08ea71d46359a753c59f0b4616842928ea69d5f1b743844ea9912a2402724c4d9098239247224e8f8c8e14f420f4e518b4616946c74e2b9c56394273ed5eb1c8939e605987f71016050a739c59f0b422f4428e8bd49cdb138c6e84e5188063e2a281c5a10b4a117e051866308611176281850108be1174a0b4e4f803a033a724cdd11f712d4e5a9851b16a6167c2908b609c8306647434e2b8b46169420883fb00c2370a70fc59f0b4a387a06ec4451ed1036606c80dd0fbd387e5a2851d168d1de6a7387789c37168c2d085a507f20fec2e6801d086138361ab835906222d7611f85e095972b2c7068b590ace2d72706c55b0ac22d8a5a9c5a30b3e56945a94e0981be5442688c3d11a2137ee34386d49bef37c41e34df38f965254a4e86c69be3529c43b4ded81e6120a6f1c05f0109376e16382329bb3049c2574dd18b4616846e844a78dd6129a6e8c127095137361f194109b8b37c42008dd89b1f01841fd458d8fa616345944d8b979215645e14d878ebe06341cb4d85873e0e745924d838c8e33ce2f78e4e95972b2cad68acc991313841f64c5380b208ca42bc5bf092d20e640587f690474ee4a33480f906a519a3c3c19d277d1db63a9854a8ed306749dc93ce860b0c1418546e384ee4762336c45b0bc5046e04880ae811b0f6c08d808d0fbd178e0488647084516f61a2824c8b671d543c54547ac321702221c7150f15110639895ae87570244323939708450e9e01d80351fd50e8ea2e83e88677094c4d643078a8e518214ac0430bee0fa2049cdb5052a024c2588e96852b024c6da85b91bd23c2406b8e25060e045401f8f2f06764f3c2da85b70be23dac6298ebd0706574c185822910ae211414a433b9e5e3c247128115007e12c44158833115220340a0813f03423d7c1968115096213747ac86e50bc50c1e06b8f35022a00fc1838f711e5e087408a84b1105620cc429880d0612050437281a11eb213747af43078bea1b744d68309060b214c4154231860a20ac4d685b70b660c2441c8230860b20dc42985bc85a31f9c43842cfa96e26b214cc1ef2a6d046608e8118845b17dc0ccc043279d04663728496812736d40498f2f1bce010c2fb8119106622141168f47120208b47a380430bee387c08c882f11ce130c26c8f3d1e961bac0cc8ebb1d5219142e28dd08333387c02185f7023220ac42080d70422066479c8d8f11ed08b602185f7023220ac6298ebb1082035c1088edd058e23dc2218f38833313542208f408233035c4d682531db9024e6da85b903aa077408c8de91bc2) (ReplayFast.packedGroup 6 0x10448fa4f8388d201ac1fe4f81948e01dc50c4f7d95e20bb45754f779eee31627bdd1dd0822402a576c36315d93dde1768c389eeb02fc50c4f6f8a7231627b4c033201d3d8e50c82f515a53d7656982f315e13d5e2c187a69ea32bc417b8a189e9755c45334f419e820bb41798be49e832fa41748c309e7f18c45f64f3d83c2043279cc40d08264cc279ac5850f113cce10383d09e5b31641798bee9e573164792c2f714cd3c865338f1985de30e278bc58f0f113c5678a82ef05da297278acc3105ee295a789c2f714d13c463fc811a816b100c90240b1816a000c0584f0580c2513a77fceff14ba0bcc5234eff85ea0bdc5f44ef186e22bc2777c0e505b53bb61758c369dd30b6435b4ee5839e076c0864ed9840206d2769c06107f93b3635a8d589d8311cc35b4eb388d23562756c64726113a9e5f6862b17dd3a960a08ea3801e02ca5f8c20102192dae5f88b6b073e2fa2750c2f118ad110e3d687a5088516f62e385c3068a16f400f831c970700d45c143438be20d0a411c03b10453a66aeb95549d1b5104ae84e8783f2534218cc5db063136be2f38dae9d03023c24444878bda121a3b4c03b0ed139f613595f89cf71564ad44e77807e3a6219ec1f1067939ce3e694ca9ce307e4a694d83abbe4ef228bc6111b05144e28b8512916f07ec45b46518ab61942736c03b135939ae01f89ac8f0f00e43c34e5f807a0fa272dc5ef275539462ad95b89c9b0bdcaad4e498b225382722c58f295539060fc94fe9c7f157ca504e3b8502380a6a7c1611a9d32263018c88874f010c1d34e37873a56f271ac7552b7538be0f795029c570814a9e4e2983e253ea711c3d5287123de10988f691df083c47741c986ce1c840e44e1f89ca578270dd37904ce09d480a4e19811e192414b45038bd2010c2814e118e6255ca701c5fb28ed37b630886130f7137663ef882b043937462b394429b7315f46dc433f8e420cfa6e2c29b1b0d370e04d8097273936f62d5957b08c936e624d8db38306153a6d6c0490101366e2e885c90c71364e03483fa9b1707640e881b69b07194c2fc85e09aef0a0c0434d6b8b2216042564d598c320ff26a8c06503cd353e11e835898c309cc13c95269797182c1194bc3863e06e25c1c2571703571403c4a0d81ae095c1298d9e92a7085c1ef8621280525464a889530bc127e60f781f903ea28524f9d5a72b5527c645e88aa8a3307f40fa8b608a27144c5b085130a3235aa491c69b01aa21e443b8801114a238ca6a81028d5b1ab42f048b785de034cac49494911f1f3c491485781aa1a6c23247a784161f6c2d843f38bc6191c22d83f30cdd1a7e3d287ad0f1119460bb860183e206a22d2c1ef2a0914fe17a8102894f362c5e2443f8a7a215c3f740078812001a200c88f1065001e0038415080103669db853e800f39447388625000e03cc08484a71dd2002441987f901b200e45ff811b1f0e10d47bd40078b3e16942418e511ce217ac3da87a70c4a3ba436a844f0896111c21b84a71f0e3d4400380390012135421f4193822e12e40c945a1898a1c1a29fc03f027d140e13789ac8803168c2d28dad0802366a253c5a30b4a3712247c09b0561122e02f95a087af0f5c5f04489834602ca06cc0d9000e01fc20784331cd5121e3b7870081b3001c06c807f090e386c77444878866101477243d79aee156c6be40d9800e10dc0038503014e0af43da87a70daa01fc004882f11ce20cc442803b0bd610d41eb8fcf0866036426383e887af167c2d086bd27c619c463a8c710c92156476940d99ede3b0432493e2800f01fc06c83d7000e112c24489f300fe083c2f5803b001220b43f1826b0d7a121c30086511f5a1cec319448981b20f5c003844b007601fc2f5820f1dda3bfca3384878c8e0244247869f096213a427589f0801300ec45b400781b20f5c243844b00fe1ed43d386d5007a123c7468007088a3d72003c4450bca00f40048003000e168c7ab8ee50a7e191c35e93e311ca222441284250db6122c2448f7509d63542243c0d900fe121c25389f3881e11147b744a788960362243c3d701b201fc3da87a70cce1b542538487096213a42758fad1e0a3dd435e8d82890f123c73b89f3090e1af472d49f38c8e17942cf85a51de24f8c47587f91bda046a243c667014e168c2d082c318ca31ac2438c70894f03641eb8a0d1cee123c222864701220f643da87a70cce1b5403f85e50b46129c7ae853f1dca1b6c35e93e311ca2224412842513e6121c4fc4a0d80fe03641eb84e9141a191c2078f56941b03641eb84e9096201fc2f2848f141a3e5c7768f5707b61af471b9438941b1e9c06c83d709d21ed433386d500fe123c1ec840f0bca3d7429f8ee50db61cec9f186bd11ca283441249f187b220ac419888507d23d747ba853f0daf1b6c412469f8b3e1684419882f0ff2239c059867303221d8c2ca465189d601fc2478f97106622143288db3008e1a7ca748f568d3f0f6c25a94388ca311142098f568c131964159448f89be37421ebc0d907ae1114714840500fd12363ef848f10490f5e1eb80d887e71ae424143d780fe38bc7288d93088a104c71440d981b201fc20a84091b26394471740d987ae0fcc30480d900fe39b4246853d082a10246dc8e511f0103661eb80d907e61824736807f0e76167c2d185a11f8614f429985211ac9))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec40b286af08820f7ca20821704360d6a357c6af0d661ec41f195452882085c1ad4f778c323e0a358c02107f907167bb86b115fa11ec0e24f77838a14e4358847b18f530ce2e785d50d6d2bce6288c3305d629820e2c6b1038a2bcc23f8afc95e707143588af308fe31ea7aec1d10a192bce0e286b10a6e11fc63a49a18b261a1c34f48b383120ac20e2c9a1038a23d44598941ab12286247ad5bb18b122ce29b957a838b26843d281c52a7e551a0e2c9a10f4a0714a9f955a8e1b127428641c58f4a522c57c85370f8e165c35889a111661eb43d28afd14322bac4a0894315761aa40fd80d317fa2bcc47a849d038a231c71485ab1602155438641c587661a5c3d888a129b207141f787e702aa1442386c70d0d0e1e227a5c5692b512be657c8aff29a231da57ccf4b2a0a318a358c9a115f23df44d086b115f21e94a9e8f329e43175c35b4c678f5a1e94ac54af993422be47bb85371eb92be679087a50d623ccc4d08c6706fa2be2633c7a50d623ccc4d0837d0a6e319ab0cc6530d2958561868394ac2716440de5611842e086c1aa560f8f5a1e942c7878cac07576c3a5839d2bf724443bd54a78c2218ea7aed4a71e4311f43584c6b8c2218e2633cbeb05d230d257ccc3905d22fba358c6b113421ae477f93bf1e291ac64d08f208d5b1ac435649a18d562be44598c6715fa1aac63d86ab1342268ca208f5d0a4a31aa7aec6b50d661ec4ae84c678d562be463286ab15f2319c57e4f35862a0e52633c6ab15f214c463d4b87970e0e7c63e4af9a95611f457c4af595ea2bfc2978c6695eb14e457a4f2b8e263cd257ccaf91ea22be47954af58a5a2bd257cd4ab277e3d720e2c7ad0d2e07140b9817708c62be420c84a50aa557e63f980b2abdb08dc1bc828cabc3012c0a955d1893a565e286850902c60ff2ab0c3e307be1422a44d63f2911551610d83e30dee178247ac51d15ed0dee1bd9561046e23d2a82cf4b29a22bd24cfc941128617824cec99d133e17829dec31106ad3d7635595451d423d743558afd08fa1aaca824f5d8d565514750847d2a8a3d749de82f30a6a31529ded54527793e6eacb8f9aa40b481420391f8aa8b02fcaa255cd8be226b2aa2d42b0d56551279fc62b1e7d571610c82171ddd56f69c6850e9e9714c42948afa9c373d2c63d42739c3609cc9bc55bb94ce0bac61c557baaf6298aadcc57f0aa156be2c98b7aaab7556c5f54f418a1e3d0428455ad8a6a14e46bf55ab8e9205dcad4c77b1237246c0d355a7844e0a1a812c26b04a64092aaacf831da60a22459d55508fe22caad1c27704ba09a48dd5555916611ecaaa8a632aaa14d450c5555aaaa568c45986ab18720bac62c55a391661aacaaa957b0a6e5622ab7c3792add562657582eb15e155ee62a82eb18695556aaa87a52a7d55ce1ae828eaae355c4ab98a5d05ca295aab9ca472ae358ec17882e7186155be18693d0aac705941ad555591661aacaa395630a725552ab1cad308f63e32aadca6305ce30d2aaaca1905ce2baaaa3cbef14ce0b9c61c553f86fa0f2aa9ec37d1f2d54de11b8286aa4f506cabb551194c60bbc61a4ec19d822bf2a82c53518e9540e0e7854ea9ff14d429c8d7a99ab0dbc1b08cd4a9f73b047d054e98b0a13e2760d4cb1d813cae29c8f2a9e83057c2564eed846e0de41434c37a3f209a4835433f82ae0cfa532cf1514ca3bb462b4bed97da3d0462b82e5186d538e209840d23e953865788aeb05da2bf2a6ac37d1e65534e9d28166a9a314ac29b8c6687d71c641f554cb88fa52aa636c52318d93dbe7b78af0916752ac23e88b2a957568ca9654a798aa52861768c34a93b183c1fa545d858e23daa1cc18d030a12b2a08c16506b14f8e1b18c7aa7a70df41474fb3808626b25d2cba510553e2e00f8080916722cc9cb8f8b06fa3eca9e1c53914313e2e2e285c327861adc2378f219e424f4c7c553d58a6e298a9e9c2ef186a4f3629a8aeaa7871ad424193bf86fa50ba9acd087268e101c9ac538fac0620ba07ed38f01f9314e3078c52a77317ec19753979f423b0679585391ea122ce9cb8ec11165213e427882d13594ede0f7839f120d22ce9db939727723eb2439c8b310e54ee6179847d277231529decbeb277314d47ae4bed9e822fb29dbd39708fa41da9d4c03b275254d2058c03b01624ea6b0089ac9d8317142e180bf1d814cc69989075080641b2998c41108164cc2182c6dd06094e869e38424a72f4e5c7508afd18f614dca158c74a72f4e5c7b1cea105ea3d8c7a585372856298a9cbcea1285641de5f5900795a614dc5f74fdd822a4e227c4c4d91d2d3bfe7c48bed14ca0b9c61b4ea19dfe2fb47508a649fb30ff407582da9d9b3f0c0358ecc9fab06149c04fcf84ea096c8dd4fcb80ce09327e4cfc9209e097c80e4fc984ee097491d4fc584e6096c8034b4b8a4214b45a543eb87d618127decfbd16ca35842958d7a9f8701ac1254fc1a00e097c80a4f358f5a1e9479a4fbd9f7a2d7c2948b4e9f7b14dc2988d5a9f7341dc844840520dd3ed62bd849b09dd27ce4f98d5c9f6750bc7d34faf8e42055ca0b4fad88fa3e9ea668c749c9f004c7274fa198f614e457e4f9b95fe31dc28f8c6c9f133e2417482f514ad3e5e57582e915a53e3629a8bea9f1714cc5314843908608ca7c4ca4705de2f927c3cf87201e100c8084f878816) (ReplayFast.packedGroup 6 0x1a3ea0585f50bee4a82221c68f0885131626284d909864bea262d2e3098a4b6ab43d2a109a2454ab40c04b09be3682a18d43120765a048045431ad0e50c48d7568784e2095c9175685a07609bc8045683a562131426c9298ad0309c412c901aacff1b6c384567d889e3c5ab3bc6112831599e94e8e9723a92e0e02a8b82a9df53bc81d9037080a40d2a77d4ef081a104c94a55478e2a1c3c5fe4c1daa8e14842998c1cac5358a4b27c5332c8f14d4573562995c614e461145178a2e3c5e78b961b88fa357258cc3631631571625a84cd21015546190878a8def1bdcb33551f807e3fe2324c649011e547c05754898bde47ea952d05f264e104c9884f178f5a1e9438b8f16a33f467c95284032539467e204840f252937c681d8411253907deb3b81f699731eb43d2878e97471f346f894b295db0da465c4abfa9122bb457f49f3957e2e8a0fbc1f713e52afe1b78abe90ef18ac36346b78f621864acb963a8a2f11f428b86b30d6a571443b807d1da61adc01387b1155d3c868cf84c123051ade225868d0a2e571435b944090ef145c072844f086e112cae2868708fa3b94b0d86b50d1a1ec414482d92c52029435b944100362aba35bc7ad0f4a3df228bc5170d0e030c2c995c708e605fc0be8ee51e42591c9c045178d261a1c23e87a529aa194c33387b70f5a1ed42398c331e42591c35b851728b20a1cb27837910ee2c726aed5511aba2d342968b60acf71f341e3553d8a1e56929ffc7cd0d89455e9ff91569a3f04940a94b5fa9fe2d7a58ecb1d1a3d51a620391049a3f2cec29a8d1e966f3574aa88b36963b14e42998b3690ef59dc58e86970f6251a463b88770f9e238c362967c963b2c74299869718ee1f241e3887711c61b1463a547991f652c2706c3792c2238325aec3792c220594a0893bd16b92c761b78363163922cea3c88b328a551a6b3b967b06ba59fca9e9469295a52c46bd567fa9122bfab3ed4ff16c959ee1e387cd18f559e61cc8aee963b14cc58e552d8a6654b2b3bc1f703ea07bc5664babacee0e6c1cf8baaacef33d41cc8bdcab2b0a6caca491b8e9605d448d56758e9205dc2b085429237246c3be4ba397460d84567567383ea07bc5675671863a0cb2b37c29b05754fc671493f129d932de5958361196d33ee06282c2975f33ec1cd839f175d33ee5f1839919f5327e51b8a92992b327c17b8c94acd314444e94a8984320ae24d5ca891356572c0e2566580b208d2b2fc68b0579554eaa988c6ac631eb43d2859329f155560a781bc9507053cb0947958ad21e5251bca3714720e7454154d9a9b253b2651c1d10b612abeade95a493571e94a9f8a892cca2abc23d9669135614e459b49abacca2abc544965f038a11ecb3480cb017a1aa435387b105d626ac586852519465554ade4aaf951211ec5574a3787360e7c51b4aafacca593c55785391455342e1778c9c953f58c454f8d0aa9ef1a4ca7b4ca583ea07ac51c4c9f992a0bac6584a9f85d6327a544c7a52a7e3292538ca89153e0bb453856658a665992b36c32706521c440a94d139a262a4ab35c68f0bc150b6349858f28595996b2787a52a7e14d4b3240fd81fa16aab33c1310959597e3d2953f2cbd325669282ef1929597e3678ca4a9ef1eb43d294f6a93b0164a4e4e9b808a0202540ca811d360dbc1b48a7c95032a445178361150134763e08dbc9a2729ec1768ab4994b593c646d3750a72296a545c6cb2c3529ce6468a8b14e52a9e6528aa6991b323417782eb1a25329668e82f72ccd323664682f719492a9eb2f8aac95172a2c1768aa6accb59945175669995a0bac68f566596760bac5885455a6ea5154b3285331a3b34741758caaaccb0bdc1778533191d5156a2a965d8a662ab2a2ac5332cbd4dd6b2e93751a460bac6575375a6ea5152b2ed65d1565296eb328a5b14420bb450d566785de323ab32cb39145a0bac58756638af612bc27a565f94ea0bb4546565da6ea2a426aec5391ab9596e15d83cf0136073c66a4ca78a3e329ab2cc5370a4a328ab2bc12709dd2c960a281b4957f2b0c1b18abe962b2c941b18b14acab00ecae6564f88fe593ab29c53316bd593e3d294d52c9d594615080a49fab06247ea564f88fa56a21e1c7cd0785281e503853512b5593610d812d2701591e2e985d90d6d59163e483c299bb2ed466e839d1a4133a61cc8ce8923b0e0c48e4cd58f5a0e54adb4b1f963e0d8c59c4a6d99aa29b20fbc1fd03e207dc56156379a9e570a6a9cd53081e105482a4d53a61e104482e4b4b9696148c29c852f1aa52d2e5a58b510a2a2d52adbc65d056956a6b1b95a90a7256dab1bc5350a6658da5c9cb931769590e70895a4ac8317ec635563f8bfa31aab1ec20101820432b1dc61907f158e610485b09e7b074479e5637ac6e2d9266fcd25176e0e7466f563796760bb4588562980d63562adbcb5f166e0bb458655a5ab4a56daa37c70f28dd0c666a78318ab7b5584ade49f3966e07ac5da45138a2655444f9562584320af2b0fc3950569586e2fc8c6a97272e4c5ec55bb8f8635fa5c9c2ed17253c862e88f20a6ab4d542039340ab5335ec68f82ed1959562e04c809703cd55ee02680ceaab701941fe55479846146c60f553d861a514c0ec83569abb14d42978d5caa0b00940a954df8af6152aa6cd3832ba9534600e80eb29bd3df6387878c8d5f)) (q (ReplayFast.packedGroup 6 0x32f659a83691979539e3bd94e72c895bdea7383c4885f1d5c2f0842f0aa150ceae9803f022a50cab7ac377285d5bce37486eb1b655bc60c6875f07295bbe1cf95589d27185474955598ad255643ca56ed8bf61c6a327c3e10bfe193a252d6bf0dd61b9c0f1850c88571d5c25285e10856152a252c4a50e52565aa6fc42b29bd5bae29c8b58add3160c69554d7831a535ab73c57f0a951d5e3ab875b0bc1541600a9504adcb184c39485e0adc7013c27193928caf011ca87404d809a4e4a327c6570bc1109e2ce8599012a193c21356e19e160c7c78f56df913e20d477ec0091df9498eb6792632dad5b7600f8152adb7002477156cb8b3a1664b6556d989be5182183c4df060d5b5e2cc85972da15b562cc859b0db61242b69c09b00595b463b7856aad9f16742cc8647083d5b361378e6aa4bf497c70556cb812210824f8c19f283a27c42b654e3833e15b2a0ec5990b36045c24953778842498e44488baa4bf002478143098dca0c22720c7d5079521263238424867717dc19d4685842621220cac1ef05da1a743e680d32b9e23e45d18801039a0654720467b8cf61a1283cc06b20f148169bb824ea04f497c931840d204d404680894e3240941e631083fc9fdf405483c8fef205a17d401d88f7283a4f3a808d015201e101480856c98e5a143aa43c3e3093e521ab63c5cd0b8a18fa81bc403206d57c62fa95f0a087410c2019040ad8b09349d756c38de61bbc3dc484fa89e1854aad806b275d0bee42782faad83185c12653838f7a1d2ca7693830ef55afe37486e70f715af613f9476acd7051c0a69486a8f7037ca3d54158f9a21f4a0a95ce8cff19fcb3555bf83f256fab5dc11b276a178aadfd5bf020559ee17b967aa763029c0da4c0b8a0e01a41ff40c9829603240de4bf994922fe452882eb18152a7e95b84c7254129c654f8a709be337c420a840f2069092e9d8824b04de098c8d756b98c3a1ee2b5bcded0c715ad6b4f8640ad67185c14247db8fb6522a524d6b305ee0bb452456b397ea0bbc525563baa920b8435a963aad63575c016948700be0b82b57cc0d14a60bdc613523b84a6099c91d42e3842e0b8ab56c1f92d155aae1f083dd08b15aa60fc83c4ad4b07e43e696a4ad4f07e4b52c9230789212e34e82d5109621de3e28876ad471a5422c56a1ab7e040265dc5ff19761a52b4fc2852d3b185c31c4c658b9e18e2628ca6118a20bdc63246b18ba61ac2b4dc5cf2ab55a6627c84f10e2212bab4bc32f064e1bb418e56958b86173434a53b1a5064ec48e3568780c2020ab41d29b082640e2b40c6930f2159de32a8694aacf1eb43d086d4a9131c5ca37c58f0f21504606681bca77b029c15f407f8c6a18dca014007800e01fa3f6c1172bed050e07c87ed00f104f60a18005027948be30a863c9bb3083c12b80551bb1348613496549a2f191cb064b6d87362db266ec19f0346454266ccbb119b20e746834c0196de303c1ce8c0097c30e6c5f04bab975633725dacbb51a42158468b4d7d9ae235f42b08bd88d8718bc3614ee997f60bb4606465d8cba3ba27e1c1b32d013c5e3339488994b07cc652470d8e521c32766c74f28dd360e3ea953e8c371cac9de433f86d20cfa2a3c731282112363108fc287b70f6c246445d8b3a117228bc59d0a8d081eab595668043081c010883f0d26081e1038f16849748bc12a91d4840f11f412585170042081c2239677038a1ec46c1861b121e5044ad2461b8c363b348cf4d838f5a1ed43d291c725065694b1482592452360c30d8ecd1c2159de3659676a7630964914524f8e7e1d0495d46af802e007c042424b88fe5a0c01093b10a2e509c38b8b4b0e1e1c541bf81650d5e092c92756838f5a1e949d8878aacfb5a1c26684cf22bd20fe08482c284f709ec41f8874a7631a4c9d8560f81420e2c096818ea76311cc9d855a180c256829d8c5172cee0084a42868d2c1e0fb49d8548580c235629d8c1c5233d4ac69d89485099e12d48d1424b80be092a8abc1d90a9d3df62b58881917a2202056c19f0282003c05646cdad06455c95840218a2e1ec4b3e80210d9a1b3c24095311e7a3df4b4a8359121e5a5c16181c4ad2f4a0c818922904ca58a2b4ac6ab0d4e3b34b21949e9efb0084a98967d00421b3436782c3038a32e42aa835d09021a9c28b837f1efa3b34b214f7d9f823df2927c7ad0f4a1ec4b4a878aa04b039408643cd879a40941388257249d5a56b48837ea93f186c12448498c9e212447b54318f96527c3624fc19f8250c2010c0212cfa0b0c3498020ad272b9456d82ed15a923ee47d967a9dd3186c7745077a0624a0c1329228804311f4010851720ed3e0e2df87028043071428b8641004232e4a18861b1f061114a77569186420d6a5f3cbe917de0d8c5f3568f97d22b4c1b78bee9efb509c7be568da07a09c48eb4f7d97d2223c5f540218a2e59dc0e2844729de194c3d687a507be18642348d5900421a342258f7d0bc1583e38b960ead1723eca5853ffa50649e420990309fdb3fb42028feea6b7104c203935a91f723ec9ff508189a612ec84043cda046404c12c9082840f081c1e6523d84da095c91e55a389a63a5a812d21b04ca46e27e0d5a3204a3f023f6c7ed04395a262f9922286cf0db41b38c3ca03709b480d540b9d2e40d268fc32f1a3e0ca296dc32f068a0cb2125c61b0495) (q (ReplayFast.packedGroup 6 0x110c333943103f607f451794271675110e2218c67159d1c4e2218acf0f5a1e944af895b0aaa1e3c3c685ff0e2651045a896f30aae2d6a221caff03e20cf43558b650f961eb43d2869712be256c65f94310b56199c469887b0e462ceca58946d12261e2c376844328811c8e3558b650d6a2d1c0f887cb197e16ac46687ff067a1a5ca188667284e28bc46784ff814e0b0a19ec33d0ece2da219ec6ab16ca1e9419e8a2f05ee0bd459d953f15cd0cf63558b65067a2b9c17980bf16750cf63558b650d6a2d1c0e284ff159e14647778e2911a621ec46488df102a231c2b381f10f96167434b82c512ba08dc590833d165653cc59d839f120e310415c433d90ca159c3a5817529da0e74aed95d527d20cf4391872527cd1466148829b27e22caa27fc1c50d562d942d387ad0f4a522caca8b3b1656146417b84ff07361d2c51794c30182321a3b3c6ab16ca008434fca2f05ee0bd459d8d8315cd13fe3558b6505ee28bc07282f315ce07145b087ad0f6a3bbc11c84ff197e2da227fc55512be256c3b185670ac6564c5678b512aca060c06682012aed11865b086b5168e1aac5b287ad0d2e1f3c2cb8519075a52b49fe968b10f221c42aa88a50d3e2da4ac985670ece158c56788d516a253046dc841916aa13fc230469f8cce15544af895b0d3e1c4c6ae47b585222d843558b650f6a0eec4af895b05ee0714517829b053a32fc5958b692b264fc42b18acf16a2060c066963d0402549a65fc6930f5a1e942aa878e990f199c16144a3830e128c2a64c8185022a2c1704c419676029c06089f30ca316943288b2b1b8a2d6a0e0ca6d16c904162fb8e5e81ff03fc0e08104987b0ec40ab881097e7035c6ca825d1cad2fa60ec839485331f0c0bb856105312f2e395831106b52e661cc94b302ea56425cad42b1ab92e3e3ec83ca971b1d6479a4b7ba0f2384255fc377079129f62c9879094d7095412b903094b3406c9144861a9a6079a429c5d30b9618e23efcabf2c2d1e1e2fb85eb25bd1afe2f49688815700ec9e79601015518ee2e685c50c750e862e683098b8a18e2171c21905c50c0e708848d0a8d08be1dd87d70d561ee2115d52b036905ee115817b045e0aea149c0f9015d08be7338ee1045e37a414980f91b4e0c2418183bb076e3aac7a9817b1ed6191c06b965505f220ac35e883711123d9462985e31e9a116c782429385260c2677080d704a6399a181cee101ae0ee41da830305ce0b941748229197e11fc53e430387760edc7558f5302f63dac1178de90c8e3b8414982ef1cce0be62f882ff2ca90a4e1178de907760edc7558f5302f63dac7339655007608c67888832845f3b8406b8e6704a63cbc0bd8f6b0be2087c41788e707760edc7558f530c8e3b0a115cee104563c74118822f05f211fc14942f99dc208ac78e8eb904610a4e770822b1e3a08c41dc82ed27c63102118c0d7076e0ee41dd83b5186230f4b828333055e0ab478485d50d7d08be1dc8a5884570edc770817b1ed608ac117829305ca0bb41184293845e3b840bd8f6b045657f406b81e503aa0ee41dd83b5187a08a45f482930d7a3c547b2828302190a4e1da817b1ed608ac06b822f077230f411483b704630eec15786450686399a117c17b045657f41db944707760ed46188c2f08b23cbc1cd83992b5e30ea115c17b1dc23af4b828f2f07760edc61783b518621ebc3d4839b070630ecaa88f0882f73b841db81d503ba0eec1da8f2f02f6421475e970510c230c46178f1d07060e647848b7b063e4ec42dc417b9e5e3b841db83bb045e5c1432c82b7056a37a41188e6700765c1406b8253043a20ac4198835101a1fe41498f0904560be40c881a31ebe214c1dd83b71d563d4c1ec9505064a137c7b88f590bea1b7408e817b06110be6733803b07760edcb828eab139e3d4a115c3bb076e5c147558f5301220f6406b821103aa0ee41da8e2528e2067408a80ab0fbe0bac1158b9a85270edc1dc961d06420c7c7ac8f710f0e3892118c3b707763b8411797050cb20ad401282b71bd20ee4b4b8ee101ae399c129803b043a20cc3fc83b707765c147558f53012202bc77083b707765c1432c82b5003a03cc07c957d1b4d08be77080d71cce094c7978227076e0eec1da82931d7a3aac32c82b71ea60ad46f483d90122007401d8231045e3c741df8c8717ea087417c828501e655f2118c03b01ae094c1db81d507760ed47129471033a08745c78b8d07360be45cc82f70d122e52117cde900763b8406b8253063e3c24181821d046220ac0068837045d0c0e6f4803b1dc2035c129821d105620dc429830307420c9436e8f708607035c129803b043a0c0c6ec8da705f203cc9e442f9905e214441987f905f20e6405543a19bd23b8406b83b703ca07541dd8bf3061600345e58f650506369c08680f914d50a4e77080d71cce094c1db83b907760a4415c80a70b72024c784838319020ccc78e83251ee217d436e821f1056210442983a105255c1e2338f04ae0b035c1638ebc957f0ef455f4cdd99ba423c0d090c8907320e409f5703906a08b2245c2810915210e22386d4892f1b6c24b429790860a5a5d2cba513595c063ec86d4adff12340779078adfb0eec35987b8adf7080406081baadf31bac270871aaabb3d0c79884d51c41193e3ab864f0aa132f6aae877a963732f41b783631635) (ReplayFast.packedGroup 6 0x162431e862f210614f483e4f5d84a2517a7a9c2f503f61f2c081880111f21b1c31689da9e5f0f841f187532dcd35ee35a8d7a9dd326fc3a494d713a93b362a589d49af70f7c1f080ef08d9356625f84bb1ff133de0c1956a99231034996479381de1e4a643d17522f214f48bb4c418e9238fc3de86ff116257ea610c377171d2fb62389078918b35ac0db47f7aad2356417047438bfe337a314c39d29b1120667b8d7b1b024fc45ef447988e641e2017c02f20f211cc043402f805e0184ab48d5905c20394043402f805e021a1d2cbf705d6302212fcecd184100be239874317da0ef42408061010a0124017959d118a11e4079848d07fa1734161964f188232442258437190e024405787f30fee1fec420888910da221c12f8e5f1e5e16d431485f7056a109490d91f30702068c2ac83a4981f0c341ad4bed8902169c3a18f532c511d0e2409007038a120423c848d0e862d7cb8094cd05d24f323a1c48d0e862d7e23f8bec8e872d7c3a185c3181d2d7e2e68c0e8e87509c23f869489031d0c5af8f532c521204b4985391dd12d7ea15962928563d74174953116bd3d767ae942b1ebf32b429c8b0c9ebb3d4c7accbfb0a722b527a9c0612b3a231423c848d16c23d4c6c784772b493d4e1bf895b061a59227a6c1892ca13ba67748c2688f3190423c8f049e6b159c0f894c2981f11cc7694b6196c23f3c6074f2f9cbe18a42fb91c328ba46ea792c8891152109478ec5bf0921310678e825318813c76861826b2149081e2bd82069d9b293c1778bf68cab194c32a87b897db3b345f64f1195aa0bbc50b4f0998ce0f3a770c1d103c25702766cea1038a2c92712ce2505ea0bcc5104ec38d221a042f04ebd981a300c1cd8c2a956b2ad41788d249ccf0a6c15c4cdfa882178432c939c97c3399c5724bad99be2f845d6839f19f12f861cc8be09d730a7c15d4e67945a0bc459c4e25942e2b6c17b8ae49bd35abc6f482f505e62a426f4cab305e2348a6eccc591e4a31ea6dccbfb05de294a2d9c7d50b65369e8c484c92305365626784cd235932fe10c806107be0114b69425f9922133c266825f197e09d41358c0f22420c948de4cbf84be46ec8a09253064a2d8212fc25b04be094c6079133064a488a304c6590c11324664891b504be47e2648c26b04a64912643cc8704d6094c9244c87a41e097c8db4c4184be42d2547c90d151e3102633c1d305c12a3e17382e5151d310653b82f11921303e5b091b104be479a5b2d66309f12d86135923a96b71e8c7ae4b55817254125a8c6ab13552cc6161809b05752cae5ca8b308c131824157809f05c12c9607282e0964307c42ad85aa92bb3e0403a807315a5256e3989562919f16143e985b090f7119c83c48058b9e171c31c47c188ce0ff23dac23705c11e2ea5780fe867f055c402833e8e270d8417688fa8d7705d41ce81a88d3f07c42ad94232a72150a2d2c5a514aa0bdc60745a585e60bd45494489858e3862231c0cd0375118635d8904867b024424441d789a6397a003c00708c21a4c57f400788c62d94230869f000e118c5b2846112be256c072942703ae2cec1798ae715fe1c5474641d7867a03949ce829103ae1184a13878b0f222cec3a287550ea615545958b5b15fe05e416180a701822b3ca3687130b49075e2318b6503ae1182003c46316ca118400381d78faa2cec17b8a2f19f62bfa003c4610e9e118c5b2833d0776001c51782f716760f3c0eb878a800f0cf407282e1044e0eec230874f0b8e173c23186390f16001cb5f47678b46546a231c46315fd1c4eac6881288c711843e88689291a118c30b87130e2a1c963c8844d058518061bb824c88c7118c5739483275e1804517471388c2118c3e886890ca318fca46460185e2074ca898b3a8a33173c2e3863e83af075cb5f446388c2257c4ad833d0fa21a24a46863505760a7c766846288c32da42308b610c022cec3898a2f05ee2d9457f8725159e159c1cf85191c52232440a8651014e597a392c60116761c4c5178aff05ee2d943458723819a0b0a389c60116760cf44af895b01ca4e743898acf040211fc5b282f315ce2bfc14e80c12c7a54bc59293808e272da42308b61067a03949ce851915fd180630080bf145d18065b4846116c21f0457f94f316561c8c46388c910ca205446f8713159e159c1ce817529da575430082910cce4ef2391c46116c21c8c3898ace8e4738a45b44713aa2a51145b2837d05ea2b9a362d5170639118623e8a2f08c211ec5b244638bc219eca7e446185ee50ac59d444385ee5a2a19ec6ab16ca0cf45b08443167611f451782f708c22da42318acf08862cec71786ab16ca59cc3e686b512462d1a231c6b5168e1aac5b2833d16c2110c59d846116d22bfc3e687ad2b2a2cac1cd847d145e0bdcb534461867a2d842c48aff0f5a1e94a7c4443867a50ac5b0433d8d562d9435a8b470f5a1a5c2d387cb067a110c5b487130aaa159cac98acf03065304ae38419145e035423188a71142200c47888cf0d8a029c3ba81bb08c2080c59d4713867a1aac5b287cb0f4a1a5c38994310b56199c46688d315fe1ffc43d87250e462cea392c44316d20cf43558b650f5a52c4717839b159e5654595472388862da419e86b5168e1e94a459421159e28bc28c93bd119d1c4e0f881fd159e522c59d4443867a1aac5b286970e26)))) (q (q (ReplayFast.packedGroup 6 0x5d44a4469f8b3a25320adc15b11a62584a158e2912ad056e1d8833129e607b42ed80230b92175c2e883df07c621ac408815502b61a7c126896112922544a76851105221ec416e469f8bb617242eb85d107be0f8c4a885110f4654fa34bc3d303da35ec2ed85c90bae17444ca89a70b3a035434b837b131e4efc4ce8e2911a61a7c61e89428d3f0f841f1817702ea266ca6b89908d2f0f4c6bd899501aa269c0f685db0b92175c2e8897d0d3e1a5c4be8d7b132a03540f68e29119a1ffca5e469f87a625f42ed85c90bae174417a89a308f6267429a899e8d2f267423d89a30d361efca9246518022009c2c78b948c031a4c16145df87be0f8c0ab8159136e11044fb43d387a650ac49b43d38a6624ea02bc203157d009e00880271276015c23d89370a6e24c202bcd7b0f4e120a013c011004e015a109c21314121f2c50742138f8a1f1c50241a59412255c29289f681fb0f741f1814f09e1009e0d28203004617440138abf0499009e10183c901fa009c43381db0406175ca458bc30f4a24e415982dc834b080cad840fd84060f241be80cd29161e9410183c9004617449bd860105c1015e0088057004e006c0678d7b2856177c07e84830b9217443ec868b0ca103f6a15837b03da53cc0538d7b0d2e03f44e089b101aa06946c189ca834b165c71488d3034a25244e18177187903f607e82130ab6360c0d28a02842705d4a79802b0bb60dec18e8213276604d41be832684271eeca9f40fd82ea0f4c07e839d1c524fc4a0482130d411a5e1bd81ed29e6029c6bd89e7138a26dc2ce80d5075e05d46c18a0b01fa1aec40987e702ae255a2efd42b025f25d429a893c80af04bcb55805712ca1a2c4b180230b92174400d869f010618f42ef8fc080af1a5cb558667025e015c4c6897d29e61a2c4c08989073a1d2c6e8942b130d015eb5585db0b92175c2e8805708f61a2c4ce85351285015e34b96ab0cce35ec2e485d70d2a53cc0f6942b034a1d3417a86fd1416271402b839d25191bf637e89c113da278c1ce8e7a8e9b0f4c508892b138e540450241a587c20f8c0d246fd8d3650c42b3855b14051b0e361807529351a7e1ef83e3088225bc49e852512f11a5eb5586871af650ac241445787c20f8c3b6412f87ba0f8422c812f08ae18363ec953e88af17242eb81fa825f04bc22b83dd07c21164a1594f307a61a2c502892b12ee271c50886a11c51115e34996aa825f0f741f0812f08b2115c349942b12c2140650585371425115e35c85c90bae5aac0fdcd830d2904be35c85c90bae0f741f087632d460f841f1942b01fa04bc0d2d56b0a96073c3d083ce825f0dec01585db29e60c743df8d7b06fa0ae4193832907920a4409a86fb03d204bc4ba896d12d2259c49e897912e2165c06a869b075e1d340bc8fae825f04bc9f889c90a6e2522097ca01138a0e74ad540fd87c20f8ca9f87a10a96015e02b85610ace280202bc9750ab225c2008cd7b07ba0f841f189cd025e1eb435589d91326115c2a589d503f625ac00884590cce1a4c4ef87bf0e9215847a98cbd0ef90046227812f0f5a115c0fd896b126a1aac40189930d2e1e9400889d729ee1bf44ef401187c60f842a589d503da27644c98d7b139a03543e5855b1b7a140405380fd00ae0044a7c89de802327643e5855b03da35ec4e680d501fa05dc2d588c9102a069401988c7114252fc20e899312520b141e987490d3e1aec4df81170536004441988472ba623dc8e0450187ba0f84766845883f70f8c1f0812f0f5a115c2a589d50d56276449a89931af6273434b87b101aa0334aca9631137e277c1d7874d02f21efc30689d703f61402306c457025e1e9459445018b3a0f7c1f1936f0ab2347446388b111aa4df42a185012cd1115e49a812f0d561ec47b289d9132635ec4e682c507a63dac2c585890b0625ac4ef89d10f2a029c22b860d1eb91e562ba89d50b12277c2c5896b02ee160c4e88f6b1ea61e5471f956113a51e5645c881b0f29366e1ef83e30e421c7c4d9844113a504be0978cf788f61dde34289d68e8b0c3419446858a6a252a097c3dd07c6264c7b2812f0cce1a4c225844f13be1d144e884f1029e25ac7a986848e8b27643df8d7b139a24d401183dd00360f8c3a2896b19ee02044a589d500e61d242ae907b197a1bec3bb474593b21efc6bd89cd07c20f8c7a98569197a1df4ac08744997b1a6c49a802307ba006c48c8917114a238c42b86c1080a10340409068825f3d942cf89d9132635ec4e6869b0b3a0eec2ed85d707ba0f8465e84590aea162c2c485ad13aa25ac4ef81770e923d4c3df966f057a26fc3b08291075e1ee41c4871d025d32f61ee83e3089a32f44ef8d9b0e2e13ba6cdc9d10a5a276a65ec993019a1bf67ae896b073a1a1601183dd0036366c0408d528c1b0e740ba874b075e1efc34d80d50b3a15a435d94c9197a204c33588651142235437e94ed297e215c30686849ecb35ec2414f5dacde26fa3cac79512953b360fd89d913260f841f186670d26112c22789df0ace3d4ca218e7b0e8b1d147664f5393260e7473389be99ef15e467b4f2fa94a274a401cd7b139a276434d893501aa0bd440189df0f7e3daca92480390063cbc4ea48039eba24d403a89d905ea35ec4e6869b01aa3d4c4eb8f65297e229c40181031ed707cc4a54f6584a227642e485d107c6) (ReplayFast.packedGroup 6 0x40222ecc7d32a11172e43385dd0b9617642e9899f0a722692433c2191512113c15d47e7807a581a101c2032a510b8e3f3821704323bbc171451583a60f42171c7e705c61454241821704324fda423c0d52b7d206e2b393fc8ca307e43e68650902318ac5d148098b164dea401c4ad2561006e0fc801a85c703bc35a82e28a2b1f9caeb821704320b6c0e987a50b621f9caeb82172ad2086416d81d30f62200c22685dd0052174c22585752c4a12b4acb89970a2a2662401c7a512151ffe34982ba8fcf251429c89ae8f8f13b4271936c8f6b185c140945a8f2b1a6c350477dac6604249e2805d00b64f623bbc04901051d3626684b7267912ce26484c709664cfa37ec55f0ad215946ba46bb99ba4342351ca8f17f11a863e68df68d2f38945f046858d0a4154206930e8d0b101c202905c8ca3248cb3d45df881a4b5a2edd049080a413a2ebc40708264ba22e8c2810c79172623684828b5715d43b0451b8d3a146a2a9ca6b14b114fe43e94dd122914963d6878c8a3f104c934451b844e0b52288c62b266d140643f93c088af0bdc47d4443a0d241c4202908287c72d4436a43e18402030481243df81ca1ed21eec30d064d0dee317940084270bd4a9241a58fb2509209bc22728f503f61ce9480805741a474b901280230f7c1f182130022558428587a303a216c422b401b8d36110a008c2130bb617242eb85d10a02254400880fd13fa14c44f7401184260dec28089f70f4e00442eb85d10b92176c4a883dd07c20f8c4b7801b096213bc27889fd0e2e0c94191836f13fe0e7c96492cd257e4b448ed81a5259d006e280896f0bae17442e485db12a2084c01583dd00360f8c4f78153026e3f8c8c184b323011406291852112bd0dee2ed85c90bae174428d837a82b71b940ad4499899a4a621e9c7cd05da1b1a109c4570426160c1e9894e8427160c1e9821288af115c29a85391411115e4ab853312bd0f4e297852d12bd0e8e4ee96a886f714d44a8430b83de05dc0d3424d8e921f0c3bd424bab1e38da109c53913e9077e0ef87b8834b010c2fb83a3101105ce2fb8fb282b704741c1830b272250da0acc59b0b321262097c20f00760244a8340d18bee3722038c0350be20bfc4d6405789d61162013c60f2cc9008e5b0824a80231ddc23e802713be00444d483b3126a034c67b89d91266008c053805708ae27542cc807113ae03444b581ed02ee11bc080881d139a1ff40ad88a11e5d0346068802280e3009c4ef805708ae275401180a7002233dc4ec89a9126a22dc2ad80d112d5015e01180a719ee276449a80111352155402b88b713ad008e01389df0d0a275c2c496ab004e008c4ef4057804e16244ef40278eee00444d4805700e211ec4a589d90f7e009c333847d126a24ccabf88f910025392013c02712d6162cb5580d1819a264a02bc94b03e6015a013c68513ae009c0f68056804f009c4ed87bd02b204bc00889a90766366c34289d702e6236c0ba80d082e7167423789cc804f009c0ac83e307c226fca6b89d502ee276c3de8d9b002226a41d9812f0b32236c068c0711022056c06889d282b70f7c1f184411366055c4a5415987c20f8c3a58ee8825f00444d4869d0d46276423889cc81a305644a54071802226a406980df126a11cc4e6405788fa24d2013c1eb1295008e34989928023004405f847d0eed0046008802702b6015c011847b2a2a04ba011c33100e20f4c6bd8173004625b44bd89770f7e03442ef896281a30df4a1789750a6e25e2011c3d30aaa07cc19880230ba20f7c1f1942b288a522c109837d0f461e941268ee105c2144406881a50b5623343ff837b0a6e283a1bdc37b130a14744c5437b83e614fa0b9c3d30aaa35ec49e894d12b2257c34d942b288a255c1be893f05ea147a038c173292601c449e41738faa008c2e883cf1b06074cb62407187a615546bd87d5079e360c038405782b6004401383d30aaa015c28087d502e60dec6bd8377184201c41e8450187be0f8c2a9844106f60ddc610850113f6149450745019af614044f0852513d5140628085df288a258a2efc1f3041514063dd87bf284a25ea105c2f501aa1a6ca92407183e6080c105896d12c625d44bb80d500e21f2c28085aa8aa707cc6bd8967136a26f410189bb0f7a51141be897f00e2154ca8989b88aa7035434d82f50c5a519202bc057128d147e3168df280af056c49e8057002105cea49896682b7004401383d30aaa194434b815b02e60f7c1f1942b0aa626f450584410a3e27fa2a9cd7b0aa60e742ef89b506f63084a2f898313d201c417a90328bbf154c0ba83af285607b42ce80d50d4226dc2ef837b18421f9c4c38a050ffa14fe038853e8d430e743a581ed1e6a38a434fd3f10cce23241488815057e029c35d4553a85653cc0f68d7b138226c44e280d506f630844c089c72aae38a2280c2f5286905ce0ad869729e60f4c0f68d7b004617441f083e306620ec40ab942b0a021a7c4e089c50b3a035471488c70fce05cc0bb89c30aa61e843d6953f079e0934633469f8aaa35ec34f89e70a6e27aa34fc17502ae0ec40f6859d01aa1f9c0e6881310d21aeca7680a705220ae20adc3d31af6056c06a894c82b735ec34f869729e60f4c0f6855502b625844a389490e960e740ba942b18420ddc1e5895712b21e8caa9949482b735ec34f94f302b6)) (q (ReplayFast.packedGroup 6 0x12c48d691a7232213848d084fd0a7a16d2199c3d90bea087c4158833106220bc41b888911521fe446e88e7149200ec04896cb140602cc07b80fb14d6469c8c891431c8e065c02c8027025e0cd4199881f023e14f436d967f092210843b5876508b929ae32393df124a0bbc52cd18d18a644fa524d09d1e0e428251ec5f10bea46b22dacf1d0fdd001629e85b50b6e1fbc42a8490800714f4504882b135a000c002884910aa124a504c88911522124007849285931dbc164821e940b24d42854a038076046a446c891111a20d44568a3c93ff27fc0798f052bc61124223843308fa11fc5019123211e45744d89154940717f427186392b4a184c28449ff93fe11ec50249ffabc63c145008251050610cc223844508920a0424186b9140613b44ff4a03a246423c8ae8a5922a927fe2588a03141246bc89184e313fe183c8e64a0989620124535873f1412138c5244a098bea4564504915c940712c48a784e3140529ae95690d7257a296632382f894930204ad2805d0a1528f624a8005135928165008f050092020402e95e30b060a0414185fd140a16c422381d5147a0d643d589d6947b160c2198449285e28f2501d27b24524a14108860f140528f625885fd0c72181c509914f24524a1427684e30422280a502c04901020174141942f2bc6160c14085fd0f461e846a7850f0c72181c2588449088e10cc51e8a0509c6152c4ff820f14924abc95e92a725564a1495a84fd0e7e14f46b34a499426280e9438a03250128168919159211e45748aa8a0522bd28f6276914f14270b0c3ef4a118c8e4e821e3d3af00b6020213dc27b078d28065008086941f02440cf80391cf128363ab8550871f0e3c15a4a0b8c8e0f642f686db27ca4f7a504c76f126236fc3854a0580763a72501d27d092e49fa500c47f0c81201e08b819f028300e421f8807028126c604889b093ff47648e791d7235e474c8e88211092d20a6a5a8dcc892f17b432383d90a7a1b6c41485c1113222b424b4839807220e408d49fda15247940cf91248d5310b42a640838bfa1aa4024843308e611b407680828d531aa4a53429380620a4a4fdc69d05de21da4fbcd870ded27d64b595bc854f126ca6f4189854e0624a78939c93e71b444f7c5f9245d253e4a7826904d642222bbc7d30aee16c24f6c7d30b1216c24f5c06700c6079a4f4c38b03cd279e0d581e693c7278c4f391a309a646024f3c4bb097a46224f1cf212351278649a814d1b151d0e388874293bf02840f3494fa3b24aec138903e920b0de44a748598bea00fcaf38859120a20d473549dd85b256da484c5f9121259da373c71b13b61b9c37486cf0da61ee24edcc650e35167e2f8821e80d3167c03446198b3e18624bec59f12f9247e2cf891e8efb167c3be46558b3e1952430c59f10c11b162cf86c493b3167cb7e49d78b3e5ada4eac59f2b15274e2cf96c293a3167cb5f49cd8b3e48124e5c59f1bd927262cf95168257167c095493f8b3e24fa4e3c59f283527162cf94589387167c9fc49c18b3e4e923dcc59f0f71079e2cf81e6937f0d7463082732d0926f60078005015d26ee2cf82170efe1e0c33e94590bc126e63b78f830ce526de35c9474936b4fac9ef49b3ac462d4a4d8d4670076588a4d7c5cf0b8e18f24d4c4e72bd110fe44488a9087d269e23f8086934b112408649a38186033453245a384d201c22cfc59f0b4656924cfd655278e1fba4cec03b2be1125e424800f092d266e2fa8eae9333087c418882f11ba239c4cbc7090b7e23824cac83502e5264e5228a3d0ab228fa4c8c0c5037d263e00996dc931b3614560839b1585262e4a1896c8d0719e434185e08a5714ac5848537194114ae294852b1621262617582f117ed261e2468e10930b14c42958d4693070a1c04344618ac211824c0c49b0a1525fe20191048ebf17e434a406980d235420c6c18d0ebe58524bec93f036d25ee0518663056125e6076802c90e70d8cb22446182ee512c43993b6846301843bb413f81f200d41188d20801b17d413784611b5d0006000800d027d01b62e986170c2a01b4016491f8bc2247c31c49778ae616c40e8958492eb07cc0398971a93621da2e8c6170ba1186630c96b88023004466f474380221d0a4b7c0111d8519fe008867e92db0044ab6464f8022193a215c011085510be008842e8eaf00443ab496b80225b92115c011045525a600896b092cf0044b354965802254aa03fc01100fd258e00894da8cf7004433d49618022551a4afc0111c1925660088b5c92af00447ea4951802254ba4a7c0112c6d2536008964c8d5b0044356494b80223caa4a4c0111d31038600880e0928f004474649458022570a4a1c011288124fe0089540927b00445fe493b80224f82484c011121124e60089402926f00449c5493580224e32499c011270100b6008802c8bc300442f049318ede19c2495c709125316fc492491b8dba57c20efc1dd03bd194617b8650921b0bdcb52474d89921d321e9c69d07a50a661cf82989217094c53544a58b46129219dc043067521ae4868a488bbb026c66a43198bba0c62394c72910d523ee5068bf291b71d4cadc48d1807623420ebc5f303ad1afe2fb86be91a717acb6648b983f259ea117c59f045d02b601c80ac916f0e7448d487d877a27ca18cc72b063121ae2e795d090cf154c8d791c704c2) (q (ReplayFast.packedGroup 6 0x3a9222ec47d2b490f6e050894c878304a40b34333888e0b0a11ac23500ba0202166d3750a4229ca165d62d043907065368b1f03810b266828361199508d61ac86130c71000e001821185062802107ca7505ca2a320b7c63f06fe184cb484003800603ee1288a00800b4bdc0cf90e0800710cc22280050916000c09a8f0501f647848f28449088e42a44fe91e900720244323960a81f7578c258816f088e00fc07d92811d3a4a1207dc11f105e239c41987f9007e03ec97f844921ce07fe04893ca81f717d4323867301f61dbc22490e282df047c41788e710661fe4406882b106e4b9491b92f124fa314c224844721be4bcc05682ef1261047e2fa8e6a800b122c2198004811b117ca3580e309423aac31c81db275d001600195e309623c14222800509c21124223811f24fa4b948f09237011a4bbc86f92f3007e0164307819f09fa045c2f89655174a02c441582ef11520be42df8494823f04d408f91df23ca27f485491e923c614f401c809109fa2824afc411f807e05bc87390dd21c2438c2f884fd0a7a047c4d6416f812200fc0b792f925fe045c0cf843f2bf105be048803f041e17c43239655105620cc44487f9109202cc0cf92e724724bdc02c860f07b500168f592f5260200fc224844721d24c140489655033e58b2001d5e31e0a28041288283050227fc001800508921114223843302de459c892845d212105be25884ed09c64bb48f5930521d24bec97a930109fa595429e811f941220aa002c00313fe2804140828304a2578c7828433000a12c42248445088e047c8d891df224a47948f482110c1e138c24b91e2823f047c84880fb22d9047e2fa84b109c6047c97c90e725fe4bac36d853d09fa00ec2488e951359047e10780fb217a437487081ff21c503ee323803b2caa0be44158833105e20dc3fc88e70236249417792e718a648e2002c4b1000a023497291e1246e459c22484470bea016430784e321be4bcc977803b2caa13f436d8ba5105620cc41788a90ff2239c11a408d88664bc2002c4e90876459a001c447011a05bcaf1800309da13a44ff8a01050209442588f0501f6047c9ae87c726e2112427e853d223e001401d8091135a3c94415411f89c613b42748647023e4d4c9ab8449133e442208fc4e309da13a42cf882b059200ec08f42c989620b24224911709fa14f450442c98892447208fc5f10c8e167c41788e70ce620cc3fc882b111220dc1a180911362212405982ef0ac2314c92840fb888e02340b795e30006138c27489ff14020a0412884b11e0a17d416482cb007602444d6882b106620bc41b87f911ce02bc07d864705f2238449282ef18a6490207dc091007617d44d688330ff202cc41588892d9620c446e8837014e0f6407d8197066649347dd873f00b2314c013899d12361c2c09782cd066e0cd436c876b023e2362199c5f5135a20c446e86db2c410b2e2fa821f105622a4199844901f6445429e82ca866720bc473882b0bea0f6410786470ce61dbc22490c12226183c36b42c9866611242fa91070592440a199c5f5007626b441888dd0e7e1c1c38586db269e1dbc9a8408d82de0234af1800309c613a450082510866578c25884470e7e0ccc22485f5221a443c885876f0b3e57bcb3f43338bea00ec4d695f1106220bc36d88dd11ce4d7c4dc936085971b6c27e849081f74da488d86db0e7e2672046d5e3000613b42748f0501f60234219936481f710cc9a6408dabc6000c27184ed011a10cc9b1408d82de083caf1800309da27fc500828104a213f422383330be210cc9258fa900b2183c2249111007659545d2882b10620b3416587e1106e02341fa8027066a03ea199c43326cd05beaf1800309da05bc199843324250cceaf1800309d205bc199843324190cce782816f066610cc8ff4333abc6000c271816f066610cc9054333abc612c4500816f089227fc14082510e7e13f422384330db646dc8579211090e23f448188ff106e22a43fc88e718a608d624a8235126105be224816e83ff183c24b416fabc6000c27184e914020a042588f0503fe05bc85990a5216242b4108860f092e111c85b416f800607fcaf184e309d227fc500828104a212c47828447066605bc90392010e7e191c36d8487273e1fba0b7c3c1242e191c0b743c18db614f439f84fd000a515c248433387b2480c90a91b9243a13f436d82110c1e191c2f68825104e170450587f3113a22b46298235092907feaf184e309da13a44ff8a01050209442588f052412487c90c90b9237a14f427e8005088e42e4048922510922824199400393fe280414082512bc612c47828449088a111c2198003226244ac890912d211a44d432381ff226e138489784fd0a7a1fbc50480050667227c44d87f311ca1fac45693df18a6124c11ac2ef137907fe32384b102df1dbc49285ed11d2237439f870a800712c41078003231644f48cb919b2132016430785f12caa00ec4158831105e2e9441b88dd11ce0b341658235066a05bc8ce876f125505be3f08e3109c2465427e808d07ea03ee28b816f01f6066c2d483c103fd000e258833308ba428c84b909d214213842f8909b09fa000a22ec4b108ba17c451e91a7232213848d084fd00091176048803b135a20ac419882f106e22243fc88e7140602cc22e864727be212433982ef0ac2296222ec8a91112) (ReplayFast.packedGroup 6 0x35747da876098035684b214aaf91ee4e646cc49bb83a206d21ebc5a707ad26c601a8e1c92db1a344dd46c385ea1b0a008c5cb00211c4e0fa87128457172c115414384d2050a4acc47f136124c635889308b53172c2d44957abae25b206ec03d01b9251e39889589277172c4a3475b8b9624ea354c75912ad0a9e6028c0083171d6c15340838106000a0c4c18b0d51039e07381888d07172c34149c5844e27121d1c1ed074525560f59558875b1f0cb774195875a06521ecc955155d04be1ec812e867f0ec419f47138d3a1c4a0a1c03502853d4e17b96ac8a7f0bac29f4c418abe310279cc39d27052516b0889448e874b6c16b82430e853cbe188832686e30dc45484ee1a7a2090caa24ec39d8631626d3c0f103cd0c6e770968e830b061418d4c67898e319a397c72f1b4d3caeb0e82a32a8919962e5866498cf13346334b6596ca144a1abc3572c2224da6a8cd51042e0d4a65eccbd0c7d2a3625f8a8d267d3c9693c8e97238d3c861b78b6e9d3b1ef4a734e6186a60d6410d872a92c758444b1400d8db60032503c40b25ad255650385390a662552152c2a505790c6e2e5831b072d389609681e68237046ca8e93de980b035c12a825b1cad300673080d696f33f2483b4085810a01847124b6d96f22db2357d45b0b9e1abc6f180471d392de6600839f073230125b6cb7916da2dba4abc3150725241e4ab8f068ef31f0c3bc89069e3b40fc20892a086370a8c18d839497c32f841964f17926a1432332c93d0cc93c1e05082b499ab335481c922d04ae474a544d463151251fc4f1412b89e204acb4c4ef18216041c0f347678ece1ee2625cc7f0736312a485c553238e402c12e91b08aa7154c485826904ce4072730cedb04a639824e1c9c306393ba6375832c99ab3354811825320253b9e8e48e97251125ae4b58af0988b0e746224ec397120e7c63f4c4d87323132621c145029600b24b5cb01073e2aea13cc96b04f247cc136905c84f309bc13c900c92d74b4c8ed82712089098e4b591db2366098c8f9496b9d8609bc12a924286cf1eac4b5435f86ce31641af8c42936700ec4d94ee19dc231641b58afe9dc30db47784ecda71e4f3a4e2c0d71389261e4c3895a9d8748cc12c92d29837172c0dd81bd008e2592403c4bf100d2dce60d8b729d5f076405289369d4b17fc38d4e9d86fe0c741934e999382054a0b3c9c702cd3a562b2856316f126fe4df93789d1b1cc40b296110c36178273dc9d10e3539e6020908c9c8f1cb43114e3fa73640d25ebcab915d22b6c14c8ae0970300d45c045578aae2f5a718c93706fd3896ace8aae9c1b170c2e7871a9bef422c260907e9bdb0dc41b58bb89ba34a2420890329b9b41e41fc8d9327092dee5bd895a9b935694b21907912b536f68e4928f04e240ca6cdc98d15a1362e0bd8d9f08263be26c2c44729dd1bd637a83289b070c4c4994d7b880e3b9a6b3c0e117e1354639583569a3b4f24142467583c219d41704cf7ab064eba66fd5690905337628287b88ccb19942f04bfd97fa0a1266ac26904ba46e2665cb0d2cb232b265ed477270932764e08932990b17cc2fb8f172449319e39791a898cb02742364c618a563274586853119592ff630b89cc97a727444e984f487af0f5c2b3855917a529b630a96c893870edc3dc89c314d92fe63d981e30a1d25ae332896a829305240164bf38f66078ca9e4be1ac3a13da5e1c37d14c92e963e886d496c34f44aa4410d83aa079408648d9803a2362560cac11fda104ca344b5d80be53425a9c47d0fb92c7e22587a6891717dc2454ac1a1f643f42068fea957f08341bf834b03cd24fe4e0893e951b13544f14a8993c61364a314a6d8eb2178246cc01311b11d9e3b3872d0bc125fe4bf90fb081243f24bfc40f12fd02d605a91f5081247e205ac40f016929aeb028d268b1f163c22c472f899e134426593448e571cbc39585e08cbf197c3dc4a59889a13e2524c60905b9284e32c85e0941701dc0398a4f0a6e294a504c44b037927fe03f878e937341149648407259526c60109618933f24cc07080a4925724ac3a0873f265126766428361162125364a6930f08124c1a4a6c403081e4c5a498c9351b251fbe9ac8f3920da101483a451fa04e1fbc28f90288fdf1014203902c8d0b1a143f7930692574b5439d92d292371e343d58623127123fe04c80ce878f0f1c87a48fd844e035c4e483510caa178246cc01f12d122760ed81d3037121264e889c90659207e001881f2ad120a6023832e904f17e4b4e48258da2174240fc281000600bc041416782ce079a3f7d3170826415a3f5c711065d0c6e18d85e08f8f1e0c4e847078092543a36cc6151e011b5e806841323e5174e22390ea8b832e3c31c448b89aa37221e3c73d21f10d563688a648667018474d4319824a00b2156c76f0eea4a4a001c35500060d745c7848b06aa11fc02483c70916000c1998a01088e0d5423f85cb0c6a0d742fe804908661b3c9e480810fbe01746a7835306321eac2f08665061a0ab206cc0d92ba50d562fe86390ba6012436b963f09162c9422485c10c261734199800306ba10cc08387df06aa0d644b181d9014a0c3415746d7889217042fe844700060d742458049046a284a2e0c00306ba50bc2dad53b090516a631a868289431d5c2a5449790525872199c4490665125601c880d0ff2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c60d8898e9b4f05140a589489acf02e4063802c8cff1dfc3c1870f0cfd2ebe5d7848c9aaf55249dd8e12869727ac1a58da69a132eb45b685a505ea28da66ed48f20f21d6cb4d82da98c3134c8b84baf86f2384a24ec49d12dd2a6e11380d6803734ac54d8d090036355a59bcb371f7a0bb46304ae3828e05346b34ac98a7214845644ae1931a14e45d74247891a091ca4f806308d908a61148a7492f32ba4570855915c503a607489788a4b1e9429246c582521b1233fc9c50cfd1d3684b850c836306c40d681e68a935b642a48cdd0e9902960528934a16f17d4b1593cea1672cec5b4839f159d42b685990ac927324e43c650b5926e0d6a840c19d2231358e35f85f50bd64d2260ccd0f1ac634cc00d8aa281572b048088fb90a3e023c2fa80aa8e9b274c25544b389661d3225ed08120ce12f48374b7396e63062859c4c709924c4a84cc7a3213142c61bf93bb0a2542be82d841126191aa66c386f70d511d363a69345096a4daa856d325099a4c32852c62d280142760c1854ca1372f742ae8bd08b9310dc2e450998f561ec43b3412b87ee04aa84bc7ab0f621ecc3b349f793ee587284ad1f1224e067c8554ee98dee3ba4256436d86da2b3a7dccfb926b64ccc2069348a11f191c17f4b758ad22dd2013d22b004e4a52814d05501f243aa4ffc7d113fd30b661883631859277e04f89dea00319c49f5859e996b191ca5c4bb386d232d251dc41521f9177e5d98d090ac2343a2edca3b1536158455145d78bbe175c2ed416388f6058a1b8c371200127fe2e589fe80ff01fc9f7438d871a40a2841d29325221dbc9464eaf80e62b6a37ac6f51f51319681c92a3080e4a6a5cdc09718c929565258a33073e295243eca1927aa299a393c87d17361c9c56145dfa5be177c8234cf3807a33ca52ec1e11d5d27a652e8a6706de28624b3c1d312ce06da1e0c3c113d12de60f68a2a851b15846b9416382c62de484186d105192de6847828d16f258a2847c6d102c70a140b1508dab5a2d8c2998b6882c711ec0b18faea10756942a38b8f121d2f265e48adaa0ff0bac50b416388f6058a17fc5f105fe4f3a1b8d07f06d60dc283fca2106da28ba83bc6ab100d41d615183969f530ca4b1a832e9f07112415e4a079f06281c82342eb95b60bac56a4c0f88e2364a0b1d6292b4a357481685190aa651dc0b18fa90bf659bc24f832f0652054418e87310d56561c6074d9b81960142607c945004a25225d5c5fd2bd52cb65d5898d0a6e2eba4c6c98d1b362cf41cc8b2c975f2ebc607502da05a26fc831cbef0a722b4a7f1c01f1fc541263178c7aa05b40743204fd59faa50f2814c6610ec1364e83c8d92a04f111c6f8502388f6190280ec47b29553f1620a906280af13b402b490b8c2a11b2433c6450685154e433890b0aa63f1280dc9cb0bc1401e39583589b27151c1fc8d930c3a0d62800ca1714a60dbc5254fed8b22053c27c4fe3803a063c4f54fd582e205b47f94fcf8bfa51d27e5c4cd099e45ba385c12906391c1620790008b6f1c2c2db87049f93501442b414982a205227ddd23d23d53ece2b08aa89f5f26fcb144fa9a7764e1c284850b0c3e3f2a7c1c411080641227c0c44720a1058e1818247091a09240b196c89ee301d45174ceda09a1dbc8284c678bfa48ba37ecb8f0905155e37e85630aad303e6078ce1073a349a397cc670e5d0d1e2ea834699b74d0474b921a8c4733b43118d0f073a336a676c623073e0e646764e25853e1caa6d5ccd919d30e7c6744c0f975e2ee25f4c30d17d2303a4ddc1d91375008e6d5802298db1a4ca44412982523892546d31126261dbc9864a898772243c76d49e39512278c26b8a8c95ef2bdc6368afe95ef148429c8af69e2317fc32a877f0d2930ce7888ae48cbf30cc4e8465b8cb6197a5f3cbe725be100c9744f658b0e55525f3c409081e4b5a5cfc0431ec92e460e9846c958f2fe43b347138d762e7c5d98ac7178e1c4c5c8438b8716598418e435f86be2f9a4adc04312b53dae16194aa9cf300f473c4f65807600fc84a4eb380c23aca6dccbcb130d008e01182c31b713d763b893ec9c3b160c27c4de383b64e725e4cad907362ba2354c6a928720e4254fd28908064a2a4d3c9a7153d26ce04889b297530864098961d054200b24d3c4cd09924a6a311cba917920e6c5d943478b8e1a52011c023010e54ec4d386410046021c05f83772bba0d1c0178db9285650842e587a30f4a188cace964912de2e340ec953c9b73532c04343478046021ca1580bf06ee577422396291aba12c4b33840f068d2d966008b64980b493c941873b250d300660082e905ea29e2600ccaf05ce2aca5b2cdb9184d261e4a182e092b700f485348b78f561eb43114807ab0e25223a1c569116d1abe3d58c0e868f48ac12c91ca83131c3c4b64023934e19042238022810b06243b04023810e02141a386af004611f4b1446af934e577caee945b0d66173c6f1847d008e357422584f912da1abca679694868f021c04283470046151c23e8c1c868f021c23e84792c850c4693f90c724fa4a04403914e810b021423e8086810b52ac1bf808506420c9415c86932b4a17fc2e593bb12b6261c3a1962e810b0dfc60085cb29561a04348872b0622011c04243118d220dfc34089a70d261f742e583b9065a0c341a38311061e17845b296c90c32) (ReplayFast.packedGroup 6 0x6e04f8211013e008c1be809f094201ec03e801b064a04ac0608201045504ae25080c5013e1a4c095827d0036128419082b908fa0e541508b2d12990e562ff82b90cb211f43ee84730b962df424e964907b6197c1ca88b70bc11286349812b00360c942278a0910920ae424ec29b10110f6e2e582b90cb2241a1e0c4d718c1006e00d80cd15060f043d687b10256112c21b941101924df4a60831f028a0f6c66e953c87b70ae434885cb0f5a1ec44a1829d0df256f42544167802e3e2a094cd630d7e47f42f391f88037113c04f82b90782194c3db87b106f204ac34986670d22112c21b849d065a006c03e807b0216041c1ed8ba9025214240b3401b865a0ae41be837904a24f2400d95b706261c4a00dc32d0b961acc35a829b2a8a2f844f184a10c463064773801b0bb61fda24ec31f06fa12744d5919e893b1eb44898808878310dc227844b0d02127404f812b0d260ae419685cb06fa0de413e84f910c21c6c03e807b0216041c23e89070fba2fcc3628ef11e9a24d41e0486185c20a6c0f0961d0a162d2a38dc71b233d1fde98680d123e1127634085cb013e0de413e812b13822c9403d80c50572241c06282b90d02172c023810b020e11f42258da717e61fdc43084ef1c8e12724e0c09f008e020446c837d02562126646919e90132b844a647f782a654145be89c08de71bcc284471ba6ea296c2988a708c53474c068929a825704ac759809e825718a404f802304fa04ac592809f02160424011807d00c21a4c1be83250b9608ac15c8659120e112c23e84731da6363c70684f10a0e3bc41db817b081e2cb47a24629813e008c1be827d02562c9434986910d0211f422584730fba1ac46c790971012042c084802306fa01f412880610572306c48386290962052427782a10a0e2cb4778817b01a2398a314d5051b423c5a24cc4b7093104ae095809f08de3b4c2e78d8f163e10dc225869100c20204023802304fa094474d869300de199c1ae941110921bec190871b057212c4278849b052218a464686bb0fee290c5dc8bdf1c9a2e5a3fbc53915a228545628ac30f7a211a314c2b905221fdc14d81d30b621eec5708a0f194a14e431490251dcd18a6678877919c22ee468c85610c51283e5e390f522f64c7c5078cda978f103c8f692c11cee45c2424c09f00c20204023844b00460de476985cf086e005c74d93c90cce1c4c2e1829b2ce11c4e27c81bd2c9252d477492b114e21c4a095c693013e120c235802304fa0b840308081008e4f2421b844f0d22112c2e5941106fa08343ee8b9316fa59244248e7b296a04ac4b74b938896202627c8d5c8d5f58ac10f40ad82f635ec6cf409f815a027a104c6152c95038683c8288813f37c404f80ad8bf202b431c86150c26113c23e8f3d2a79027e2278209015a038418f809e8bbf00d403c43e18b86384a104c44f04110e4e18686af0725082634982091aa6172c056847d211a357458e8ae3073e56d45c94209889e20241bf80ad07c203942e58f3d1dca08242ef8b2d0d0a1a4423990791b71202622780ad07c23b9410485df165a1a1423c82888bbf533c14d94f08ae315c420890368ae340d42059294867b09fca3a40ad978e19043498bc704a2344ca1585f9074218e4545844b0b9e18542278437101202b42b883252dda12c47f08f87043a3a5c41987f9191a374463290cb067a4a5a2b8d42b0b4e3e1c1d3821d106623046468c65134e374478e8e970ee6432c0d18570815b0ae413f942b0cea0b8414d80eb015a2b846e840ad857218e41bc82512856172c14d83bb0c2a3e1c53683a7043a20cc40687f90bbe0c9437384b11d2e2b84857902922e202b487545df8bbe2d2a689cbc7090610dc2fc863915161854309846d1a130784a9e4cdd8d02113c7834bc799ba50ac5e39105178e342466e4c95992a344a684d42b05122ebc64694ee8b87523c2e143fbac7603ac07783fa978f3374a1585cb1a1208145e386910d02113c225937d282203240dd831f12ca0dfc15c872b06b60b64ac34bc7851208e4227844b178e0ae2684ccdd285643f4349844f05720a6c6f88d091aa543f666e82890d2650ac227846f057241e414d90c195c21a1266eccdd089e2a0c6ae4fd9ad064aca66ed0c1089e0ae22e1ccdd20f2170c7ec50c1a1fa0ddc1be90c122073f04b1450fda1fa440c882c6a31be1440e1448baf28aa53ba87ec29b0d26354c241956915c20df41bb90c09013162c06682050572202449d8da6a1f71374b1750dd876e23ec5b645778fa615dc3a981d51395332e0e985b0994f29b4b254b0b9996329c5858b10994f332cb2c8ca6a0331dfc3c189d6929f595c27c46e3929e488c3719018a1834e1c24190c1086e091a74ac19f034645ea6bfce9516e50a361468d7e837f08e401640e1a7e6437204fc0bf0b960ae402881bf0cb2027c070831305694376a1087a1057206fc7728659013e587a585c51d0a6e2c2a4e9c2f505ce32aa2a4c9d30a91434613b826b201d430e5a78a2505ee2caa812cd811a4e0bdc55b4ff1840a162cabc4f07840a0ae42c58da7837651247834209841240925e3c2b705b2369a2efc29b053a05245f045db8bb6177c2b082f7178d3b660dd814b12c900de01b80411fe12b8e7728ae31db1430624190bd886e1e4a6d3cda7037942e68e5929d04e240d27dec0ed049d)) (q (ReplayFast.packedGroup 6 0x11fc2258023020e32040858109100a0e8403e82830d261d8475282b91b4e347a3b0c10905721a4c23f964b0c26008c0838c81151617e42398f05021604244298805074211f414189072a761f745f989d70f820e343b08327171624fa3e0d59f2b490a5e30782968eef17ec4ed42cb833e0b2a3afd2a101a247623a6ca4516e5147e23f8a5308fe11ec5278537142d12f630a87c089531b4c36784a8867b15cc24d89770b621eaca8140ad8eea19ca055c447067a1b446bb80ab07760ed400d8a651e021854056433d888e02ac52183bb076a0cf4ab880231b150cf60558a4301ae089c0f183b70f5207541dc87b3051252ac57b8af502ce16c4386850d063a137c26e832c8157147c22380ab0da2190452180ab0da217e419e8d7706fa0e84545964b0ebe184c30a87d30f721d544048570895f0df404340ab948652ac227846f163e10dc225847b148602ac22385cb02ce4f243a683472d2a12f47698205165225f43d181d90306143c2578ad116951d36055808704fa112c23d8a430d1a27b40e9874d130e0b8438789488e9b290c3a6875b8e2e2bd23a6c0ab088e290c58f847b14ca1a3421b844b0b9627b40e788db03a219f43e9816708de467c0308d8f2afa1d34a748ee8897b021c13e83472d2a3b4c25e87770bfe278c3ad4777ad2a3b4c1a3808704fa059c3bb919f09f2202462894b510051dde9e48167008e55f44b4815300ba2d743d884ef296a1dda25eca65233d062647a8539128102ae2278a432956290c0558321097a0de4144818908f650ac2ff8cbb0d2a08547b28447274e0f8486044bd88f6290ca1584bc87ef0fdc287434d88220d325c9c523179d2e1e642903a95e749dc817827123892b066868539165502ae5218447158202ac5c94ac188f62b021a6c40320e509261a68248958352ac055844b088e2c7c27c8df10e5e3142055c44f0156147e52194aa815750ac23d8a43015612f67509026825325745f0903a8157290c1bc837d08f6111c28f84bd068e112c21b837d06f2094414480ab07c2081409444bd8b1227b429281d305124e7470984bc8a3f0c7c521847b0a3e1cac2e58289047624e63e985890d1a24e228fc44706fa112c23785cb051241e425e82390a3e081476c451f95ea052407390c0897b2994a7740aba85602ac750895d207240fc80495a3206902aea1585cb04a20de414483e1025206440a7814b1c560534a308239015504a609494ef1bb22994162851f0d0a2b048088fb9170e4ea407c862b1fdd02ae56094ef01562bcc07c84bc99471dbc2db8dbf2755327e2588af4990b05ac8ad47738ee6266a63dc5850f2131ce62a94a118e9319630986152a793186a658c4f08fe03024b5cec30a7225aa627ccfb29952e1e5c38c5698935b2457b44f5959614e414644f389e6111427a48db91b65a545064c47889a1e42156c773055a4af261bd2b50ee24ada1c6c9c9071a1ee2614cc4518b51cce23f94e0852f0b1c02c82968ddf141430e86ef0e6530962c981ba97fb17c4a5b965497170a8415c4b7d8c320ffa25bc411081e40521c7c4b720cd077e5be90b8814302840ef8661071d2e165fe828e8acb2e142b285631715306e64291fa9833085c035802c970b31e42b48b8496ff313c5bf8399188d2fee3d4954297eb15c4afa8df097c71cac10a4be19d4e3cfc8244bdfa01e10548fc4bdb8f561e847884ba199a62e842b08cce8e03179c3804b798bd6179c2f292248e031cec3804a7f888e0af22accc730ab124de0f58b7886b70a8c15d434b8b9624dc1a5835a845329fc1148a4e97ab2e1463c839d18912f1e71f939b201e094c8104bb9a4ca023c87f4b7da1a230da24fc025093e3c5a5bac2372ad12c660fb8a668a7b4c2c29e930895db071453283bb0f7107de78c8c7a83d307a40db81f695ab07d40fc8a2495a313c419284ee94bf034c06f8a5e81e3025c0784a6194c2299c2988a18958f17fc73d49f993f22b0a55acb19165d1bce36286f3158d29762cb859b0b3a34da522cd7f16ea3092521c447146f1a2c00d4945938a093a0c2c025030a0ad2122c24512891b7e36f8fa894273fdc8bd8271224d258e376896e8593258c16449998ee2266233fc2170cfd0e2e050838a930f172c4c349b18bea26c21bdc7cb06f51d763ae9074941f0de4011431984360c624f1c219142502362fd808c82df17ec0b7499f80fa267a1b3c7b106cd23f610d88fc8dcf17ec37349998bda2662327c5ff0c9d0eb60fa83ac8aaf3b842a344a7894e155c84d455998f231bc2b08b84851b0a345ed8be30ab22f524e0cc5b1e2631f24ceca5d200d259606695e092c70dbc576495f933a324a052c1d903c202924a4c5252c3122de42481a303424242459c2e11492076ca2942cb80760b2a430d695068e00420a6c9650375051e0a6814700590a3614685670ab635e2424d16125a2067c86c4809838a292453247778a1e12ba395c659116653aa38dca6318ea0bdc62a4713846e151a260c4c12cfd1be6ac382410f62258a362c7a3212d1afe56a8bfb06de2fd2359c9bf28ea154a25ec4bd20f5197e44484208bb71cac4af41bf853a06fa2d2c7a31945152618e80e7049d12a626f85488943327c51b8a870732291224ec05f0eed091e9c38793048d0f6e2d28ab518510e5611c89488257252412740c1888e006a04fc1271409) (ReplayFast.packedGroup 6 0x193c80282770da246aa132c2652146193c802845523121b4420991aa84cb1a2c89b864f200a1b448d5826508fe1ae48af80f900121034523882f23260a3c42882fd058a2eba37bc44921451996219919c8c9f1bdc35491ab226e17ac8af864f0eae428c8c480091056222422386652359193e3ab864e8f8323944768889106a20f411147578d52103c8d546f78d5246ac37b91368e83401435491aa8def09ac8af46a994021a16141832e8cef11c4001426584ca428c209864f88924622132d145006a0994111882b111217ac32791ad0cca104c8c4466588664674212c64701220e145fe8425088a15848d4464f8826111c8c443e38fae0f8a319c1bd12ed182e0ed81d3036d177e9e888fd0a8d0f5e0de88da85bf0f5c6be4055a9320b7c02a824e8b57159c7d945a998d6242c31c45a187922d6c1e544db8d0e311a156d083055a30da25cc16106a512966858d5a890f3c845bb43758c461a12198c44d06620dd47e880a708920dcc0bd84cd0f810dd6224817b06e6029c26387c086e7094401188fa86bf008c0b1433186ea121c198832506e63ca41af87b70f520eec1da8da31db6104c351817b08aa1b52243c33110a50d7e19883b9076a121c062835e890f0cc419280c501ae089c1dd83b516be3b6a1b9c33107720ed41bf837307420cc4062902c86e70cc4025832506e62e7c5fc82a7204630721bac33100450dce198832501ae089c1dd83b502c61a8c544433186e60cc42e581e30f6e1ea40ee87b3169612942868a6d2dda387c7e1864f17f50dce0f187a903aa1ecc27284eb0a1a16c4ad2433181ae089c192828685a30e847788a9b15a1098674d824980be2b4210bc5ff0cee4062056c5ef015906662fc96950c71050e0489608827b0a2c816411398c20a3a083c7ab0f46271412440b7aa66244a058c6db0b41029684c850880f3173c2e689ed0b5616c202ac635051d003652286170aa500068df847f00f2489c052926100020154815800d17c101560008079244e09f4011400d84fe3f3a000c00124de01e49138617014a49842fe847f0c710006006914b24b6234c41888dd106620341378625007e02949308079244e0004258805524e61cf442c8daf24ae1b6c935813102da2bfc058828f15cd02c610b805f009200b405b8a7e80ab13840c9926a80030294930800124e60154af4902a80ab496c13785eb001a452c03c922701e605a42068b8124ce014c310959a800300348a5925b11a60294930873d000240ac02a92548003234c000883080ab02949308049023239f4938400da4b60294930925504ce015481583a124de17ac10f800d2bd2066493992710e7a39f2006c4b109da138c939800d24d5015692d80a524c2015420a8bab24dd02960529267080e101481583a124dd029603c8479244d01e603c810900f20e8493780a524c2495419d90c50216041c41987f90046010c2f5825901e63b242e5925d016202bc0ce808b193a452a088c61501eb17ec31c4079a05601e423f841524de17ec31c8615022101e6939822700f102961d0926f0bd6182c12c847f088e042492a9271057a4314b2a86bd105a2bf43f185390c6501e68158c610bbd01565f0844900aa00c4862405580f249cc39f8055022101e627680f52295015622490c5096205c4052922700aa0984223844524e249b407a914b09c649ac36d848712061fc492a80f900f1029610b9549014a452c08991be814b11242fe804f09c6111c05283670a190446205926681eb49740b48033237e09b4088926b022649cc30180f509c20874419880d027a0134160413d88aa43140ce813d099611449364113800220c45d0411184da05a408b84b901b103d6301835d00de40b48df826d026a172c01986eb09c208744198831101a218c205926701ea1d0493783270c2a18e437b87570b52199207ac6a924ba05a4019837306ea0cc4b3c89f70272045492b400190c6202c46e816900663b2c763873f09a2064c9c485b7027a000493581130222136c8df826d0bea2e041ba81ed0f861124862814301ea0b44b5444db83420e7c93684db16552f8620a926e979f1904a3b81628bbf03cc92d8ba110661fc4136922700aa05c42ef4ba18bea00d413689ac973f0e84b4349b58be226d419d4b8bacaa17c43238091070a20ac5fe88892b312e261408022846330b447a40838462020a422c19f07091fd604788450fea239ca1f80b3073a322a5becb7d2112103c8374b7d882210549a44b5f96be55c25b9c76716f922e63a5839d1e691e2e17b878b117120a6414808096bb0b5c15d4785805a08f418e47818f0a1e044e8901a82fb1a4c391406d83b605f4036480990120fa222fc46f08bd220644083e895a30a1c011438580760e147364abb807600d47f24a4584a2008c4df49dbac0e5474645497d8fb25232365d4cb01561b2a4bbc6bb11b51b2e2fc86cb12820a1c02f94cb2afa17fc19749759dfe00bc3c94969896225a2146cacb051a14dc1b48ba092d35144259495192a2008a365c28f205919de3e885fb0efe19dc36587c7203525263eb93f48d0708fc3414941804640b249fc0d30d3a0bbc4ba48db971214e455d4853876a0ee44874809973e39e2125c24b1c5d0f4e176947907a51abe2fa86ae900717d42fb92e28f8305ec0688db487430e846274761a4f203448e343a1a996))) (q (q (ReplayFast.packedGroup 6 0x11f429a8c72854f06d404982571daa0cc46ff83bb076e3aac7ce8f4506e60b0c741885d1cba0e1212bc2a706621dfc06b8227076e07541dd82c32c921b4412b801b1a390cc60538756854f0eec1da82a71d760d5423f877f0662268c2268e1511b6068476743558776035c1da817b14ca3c5472a86d106763b5c41789b511ce3b2433884350eea3b3a153c3bb076a57f43bf8188812706d40bd83b707763be476e8eb71d563bac04994eb2bfa0abc77d8ddf0c8a17bc1db83b506e6395c1c28bfd073e3112049c3bb076e3aac775817b01260cc46ef803d01220a9c0c880b30ff220cc0bd83730f790a9e0498331054e0afe51b82c2854f3b740498331054e035c113828505861a4c21e42a781260cc43bf83b707764f24b244093854e28dc27f8092854f0a9c33b8092854f0eec1db8eab1dd605ec0498e57054e17dc1c241b587060afc14880d7076e07540ee83bb076a024c05381b50572236c33b82c7185e30c41cc835487070afc148817b06620dcc15c83831dba395c4ad8ddf1df605cc41987f91d021e7a1c1c33101ae0edc0ea81dd07760ed41638c2f18620e0c1cc839b11b6309461d438386620eec1da83559e8a3d1c3bf8354857f199c14887e306620afc09a817b01ae0edc1dd83730fce0b1c61785690b72379c1c18de08ad30edc1dd80d7058e30bc1da8c310bde00f42b487c71cc60e6c4ed47e782f6395c2b48dde8fc7199c148817b03aa077415d8093014e06d446d87c70cef19dc70b47c781ae0edc1dd83b5058e12246188c2f10820e64415833b1cc51ef60b98e568f3f112c77945698bee00f44d68833110a388c41788e70ff220ac42093a90ad21f9a3bfc3a102191bde37b88da8efb059c0a947578662024a3a0c115027115a60f693dd1c3250fc3f38c8b0ad21efc07e88172b9d1cb61d08080897745c48bc91770976034237bc6f722fa42840d191a682773a8c09d472b8a3e294237bc6f70342067488d46f7a1ee067c99146f18de206840cf90f48de3420499046e999b22f041cd8ba68dbf1b7c37482e90a6e29d2374c53715591b7e29b89d280f3261c4ec81d300f1046e01c811a8d3f1dc42f689968cef067476e4665a13e469474a88da8cbb11248b84659889a45e230ec44522f116a62199174839323c4a06885b03910b5634e82d48b47237449345498bde4f7a24fc017093d129e36889fe87ef0cc43be438b8e5a0fda0f8c1f1126d04b6096838a81070e84041402188fe0082067c04b019e06bc19889e688a300742a44235874208d221ec3b521b905362e5814c87f31b44653438d8b125a021bac0c505b311fc161802105710ade2b38e290d3e22e2150c0ab0da908661d887bd0e421e7a0f5c5fd0cee000c21985a8837f07ac0f681ef1441044e3e99085037e209c08982190f5a292210cc7d30d1a275a0dfd08529d6044e3aa89cb2c95008623e802080fb0e845684021a996008432c8219056e1a4c348807d1dca3cf423984470896290cb7d953b0226364c80385db0e8a51d4860411380fa290ca9d844b056e3b94b7d844708e63cf4349802104320ca408981bf062a25bc0069628837f0ca47d4961d0b9e26bc378850d09de12cc1fc8374822701f45218021065254ec22582b71dca5bec21b84471e7a1a4434986590432094408982850c2e25bc5069545194e2e3427784b30c461fdc56584a71ca2148c6a6407d8d221a4c01083a1004601f423984470182168ca9d865d0fba06fc011823f11fa0ca20dfc05f04320cbc19482a1024a06fc36f42a184320a846c140e5ad3e0a3a042c8b71092438c0ce916880430084011807d00f603942ff82150cb2199413e82d9044e035c37489e3047e086411d89070f5a1e843d58659158e10f404284eb0af60e32042c6e9043211440a484e505420212228c61d09e110f6228843d2be632242a6838d871a0c9a332c5ff01ca085401083a1088e168a16cc5ff01ca0b644f180210046271413e953b16a518765d4832685b30084011827d2a76089c06b80e50c3a11f416c87dd13a1187637685cf0042008c13e85ff01ca196410a807d04320614483844b2df659b2072c5ff0cb20864072870f0bc1039634985ff0b9e1e0c3bf89c501ca00841d08be306422b42010c61d0042193e32096b32c9518762ff861d1486085230ec0210efe1e0c30e82b7021a272c780461d8432421410b40218c9e18742ff8215210a1c3c190802112da22cc395464f8bfe187410a8959210a1f1c4b6813c8c3b290c147847d148a58a2072c0e5130d168e00d8ad08a2b1f5428a44558a1a142c30e83fc884b0df4011426584ca178a158c5911139095e351801b079100c601891890822103c3a0408b88ce3b4a018d1370866467422291a9088e46b422490a3006228f4158403180621aa480285fd0116094412b9475228900c637b8665226e111c8d680312caa20ac44491ab0bd61092018c031200a0bf6128802285630244b2a8a110c8e0e142b08bfc84cb17ac44f8889106a2394111862f27bd00c68af86f7235600c422391ac80631af42f280f9006210cc08d919c8117193c802915f08aa428c07c803104ca46b435c913704d228f46908833105e1fe442882fd058a168c9d480af0c8a453404582c30561115689b864f200a457c1348265147a00d44d6882f11ce46b435c93df08724672132d15f04ca) (ReplayFast.packedGroup 6 0x10e47d5441f8b3a1664323841f113e20d417e81728c3b16742cd84051fb62e2475a80590c1e0fd44ca8890811f228445884650f32150a000c08f0122000230cc76f0992266a304c1f92d4116e63eb86d48b5345fc2049184869b16a4207834c8b5316a4205840920d516a67e2932e8ad3328429c8b0889ff11cc69644a98e2a1c3c49d448b8b96085a159c60129560136254848b0e2e013430082b2859f17c416742b388f612a4245847d0b1250ac3e985b10892111c0e995f30f1e1d443aa82b309fe18ca2b2c0030abf017c14342b38566005438b93928a8b11bc00144ff838a4e7453244a98b12111c3c84129810e04a21c3c5f1095105d60ba838689772b245c98ace895317b48f5448f8a722bc2245c68d0b12180c3c8448991b20202240c289175e0a3a049c0930e1511e60498e9880ab024c02a42178126085a21ec09313bd105e049878087db024c5b940a5812602921e1c09309510f060498b848777024c563434b81260d2a0d8c09303610ee60498fe2876f024c5ed43b58126196a1d2c0931de10e5604987668723024c5e9438381262afa1b9c09313d50d5604986188663024c48f430b81261952184c09313a90be604989d085bf024c4e642d18126272a164c09313910b1e04989c6856b024c3dc41e78126079a153d5850936455a034c0930356310c0d7806884b7024c373425781164a34944848b2391077626a81dc848b07cca724231812625b2114c8db1ba2313461441e38c3e09120eac39512ad00c626684cf006104e608a819d0271066e12880231f8106160c2840b080641520c2d3070822415a045c08b22e211240c2917b224e022c8b880f722fa424c0cd8ff70006020c22d915105860944140881f2caa44ec4158841111212242f181d48337449c0cd826922a1066e04591710c3a022c8b880f722fa449c5c585a8830b03dc8be81e30c4a066c509912701ee45f411491750c8e061417c90928453022c21991708337449c0459171033603dc8be844908661114849917522f22e2c1288259093a44ea0f1c6bd22a1061632e808ba24e45440f1917b030a10447fb80f722fa1af4135840502e645cc41786210116239c2a4917483c710447fb818500be066c1088e3b105106160c2840f22f506162088ff7042206142019172830b10447fb913b22a2458412d9127067620ac41b81e3033603dc8be8e930c2a3c142a3845b04520b1c8a493b90b82061478a897b136a45d2114d3b908223fdc782845b0c2a45842e09151033608c40c2d151224e0cec41788e7106622144158889008610447fb80f722fa0aec1618b31197e0614322866322ea396c480841f0aba19620c2c5cb0bc20ad43ac818483c744ec162956918a63c148b941dd89a600c20cdc37508fe066c8b89151038a449c0ee917b07423fdc134840722e6185423c913b164a078c8a482c717ca07a6630828483c703dc8be897b22ea04fc8498309091d07760cd840f22e107568a4897b22e9066e23f8fad22a203dc8be86bd22f60e842248ff7212610cc8ba813f224d03de225844701ee1a2c07b8687033645440e2917122f21b44238844f086e45ec84981bd22ea17a420285590aca397c8b9853b296a21fc83c88890c1236648a4419b88f603de89381d52292066c07b9171285645e48a8844f086e11f40de91751d42299446d8251058a03442af8aae83ab45440cd80f7285645c48bc80211d42094489381bf898e03420cdd17122f2454400d86910d2645848938267097603440df84b12c5d03de0ea917122f24544333844f086e120c84981bd22ea116c04881dd11b6066c0f184210ab6157c5318c7501ee1b0c068912683c745d40489151113e1fec41a82931fee25d41288173224d07768ba917108b645e48a8801b22c2449c04885f704ce0e140b980d11056157c32f41d5812645c48bc915101e600848a4844f086e424c0de9175007a54d43f987fb1082222444388f71b32075c163853b190e00c489d86eb12da0b7c2ac8acb05da006ca9d8535176906fe8b8912700620f0406841a985ee38ba0bdc5610e9205dc0f78879103221bc18581a90a8a150c08b8838816f0a6c1c881db016d02c641888dd016103061648ab5168d024e049844702f603041da83bb0312095a0bdc093021b112416140d7837e32944fc40c1821a11cc23e87b303c654f40f181dd05a20d740498447021201bc23f80f301ae0ed412b80c107ca1ebc1db87a903aa1ecc1f784330d623b4c6c785cf0a1a127c23e84451912138c4628b1d133e07a43c48ae1052208a41e188751126105c35e817a845353fcb29848081af095c01188fb07760ed4153907f0d46035c1dc847b0a6a0e9411442a78046043608680928183095c04983bb076a0a9c06086a300460436224810c81830a9c12b83bb076a030423e8b368183024c06b822701820a241f685c5009204641da83bb04ae0a9c1db8a6527920ad47c142a78182024c3db87a91085030606081e588f63572060c0932bc617f412b80d7044e07940ea83bb076a269402686a314ca0a1406082c284af035c72b82a704b2095c77c42a79cae024c2198447089211147758efb1bbe2e2c77942578126094404188fa82f7381474489b31f45024e049840f02f506d623f82a081271ebc1db87b70f521ecc1dd83b5036a024c12b8ed5054e53ac36a8aed0e66)) (q (ReplayFast.packedGroup 6 0x5b3c2238e06845b10046f586e7080237ac020822d1bfa132c20f8221080637ba20fc4011bd610446c64221ae0e37d46e9861f052a381c44389f3106a0882200c1052bd2180c6c6840b1bde4e4c00984151c021854a2784710c7108b611684451bd508b626784451bd6010410ac4351bea112c30f8e06820b13fc116841f042a10047038105088a10cc6fe92631be913fe116841f0802041422284c91bf91006224822d883e0854082822d080237ac7b68e6909fe20aca0f44ff911210e4269d6cf1ea91006208822d8ad6107c10a8105045a37ac7b68f610802498c21c8f54880308b42b5865c845b041426684d30ad608541168fcd1cfe010c30f8694845b134c10a8105045a010427f84011b8d11de12880d088030854082804109fe11dc2008fd717123ac402287011f1e19dc3f085008e0311dca874401808a041402084ff042a1014a878f8e845b134c23b822d0e021c2402184008e13085408284ff080a392c6e38dd51f1d1c0610a81051fae3a1402184fe845b11dc269822d080308540828e8b1c1e365cb6b957d1f2222ec0308e530fc219dc737422d842a041402184ff1c96371cb198b8900c23ac47c7822d080219da31dc25501a1134e082856b083e37f4269863b0cb7010c6e9447788ee196c380859d0b2e11f423980c518bd1c0620f8d8d07421b9e2078e0088ef11dc2088e270dce08547b681050ad63d843b785ed0e02240c46096d68e031c242db86dd0e7e5b82373c56b0822197632e81048d2b10e47cc44ff8be613fa31dc1050be6107c10a8e071bfa13fe44096d688ef04d42b5859d0b2e1cbc27c863b08ee13fa32dc41f1bd604246d4447788ee14e4698463b8b3a165c5a68477167d187e75496ce8ad7107c10a844d086a381c6f58df52d9e222443f856b099a041220fc41f0c3e041431d85ed0caa196c34a84351c6600f42f683e9110e20d432a840f1f3e10442018db11ef2011c1d09687044239d234ac03d0bda0fa444188bf2dae221c41a94671cfd196e082863b083e187c01e85ed07d2221c41a88ef110622fcb6b865b086a39fa32dc03d0bda0fa4443883511de195473a461f883e18ec08286950cb610cc22286e7026a187a373c1050c76107c34a865b088a10cc7cc96d71182240c45f88e90ede1b9c71984e317563e7c49487008c3f39d47cc8e332dae187c47746e78cb61a5420f863b020a1b9c7ca96d5115622f4b6b84451f311b9e219865a8d8716742cb8a5d093634b232dc6951eaa107c31d81051cd210d47b0865b2dad1a5620f81050c7616742f1889f106a1a54a338e688d2b11142ce85e3113622fcb6b8e7f0cbf167434a441f8c7604142ce865f0d86133420f8f608d8718ec08284cd088a1ac635884351ea91ac62ce8e690d2b178c407889e8cef16742cd949c8ce30b1c040441f9cfe519c41588890bc6107a32fc4c90209196e30f94668c770854082859d0b3218ec7b6865b09623a2c2228fcd09ae392c2198bab1f4a3f5c04896df0841109e048859d0b324ddc213465b842a18ec7b684331f4a197c2fe8fd71d1619c432d882a8ce3085477e465f8122085431d8f6d020a16742cc8421113622b445f96d51f7e5b8c7258427088a3f3232dc8892d9518ee10a81050be6133420786551fae3e9430ec4031f1e5c1c2088dc6883f10cc7cc422184a205ca10ac215088e187422781050d96112c11085f3099a19546fe840f1c021b4420f856b852a374a110c6cb0b32165c6f58f6109925b2c44f889b106a22fc2b587631cd217d411096db1ecd088636886950c7609447364215888e10dc30e844f020a37d47aa821508963e6210ac4d30ce2196c73a81d7110e20d43b186cb081e3e7c36886150c7a085412882211d95109e2cc859729c5107e43f8883111222fc213841f1bba1d8c10a465b8b32165c0eb84d31ef91876223861c8cb30244b6593b505251956b6588951cbd187632f8a370c3a041432a8f1f086e3d54b65865b113d195632f8a370caa187432c81048ce317cc01e83e910fe2224b6584031ef119662f9803d086e0fa443f88892d963c8c01e85f3086e0fa443f8887111220d4b6586591ce9197e22786550ce21b446f5867713de094432f4677889e19c43688deb1bde17e42ce859b0c8218e412886070c2e375c02c83f5112220d40b98dd28ce3113c32a8deb146e3794700861d04ea197e0688dd28cab112c22781050caa19762648f608cb720d473486598bea099c736465589a6112c6fe84371f325b2c44f883511a239fa30ec61d0209187e41a88c28c3b396422584471dea568c771441f8b32165c2b54265931230241738c8e820b09947ef84471ee63a4420f8fab0896113c7e98e0b2d96222443f84c70209107e13284371fbd09967488265083e10447b9449d84d226b220fc41f0892382a20fc26508663eac09f8f0284cb16746e5841f1c1600ec13280f32d763eac24e84331ee512766e582650742103c7ed42659b96107c705859d04ca3f6c24e8f730c3a10d47d585e32e06227a30ec49d1ee6107c33384592e0e3e4c07d861c893b107c7058433088a020c7d58fd304a22e2a132c41f1c1609947b9844508663f4c7d58b8b04a2096424e8eb484cb107c705803b0b3a187c7e9843504ca3eaa30fc41f1c16187c41988851c46077420286571f25187e92f841f883e11247b9441f883e) (q (ReplayFast.packedGroup 6 0x17fc9be838a84070e54082811d0dd6015c25583fd05da0a9c09a808d07ca1bec3cd859d0386165c6968d4907760eb4a5a84590aa20c8c67386670f420c949e88cc907aa2efc1018d03168a0d941cd877887ab070c3cb8742875b165c176859d07fa04142c08bbf075a069a1ddc5970b3a34b408286eb0df61e6c0e381c30f2e060ca1c8bbf083e339a1cac105023a1bac02b84ab07fa0bb4153808d07ca16742cb87530afe11642ff87830d2619f42e583950d5a317a08ec2a707fa015c04683e5020a04743b6854b08b21e843d683ba823b0ff415394d700ae0bb40ac808d007a16742cb844b0afe16040d38bc512e62efc5ee847117b208b404683e7020a0a9c191805707aa3e547d28f0f023a1b9433488af1042096c3138f9e834f0ff42bf855505da04d408286fb0f36071c0e187970b2e10040d388131032219448c877b19ea0e241488c7908960af2200c2ed07fa16042cb857f08960b0c5ea405787fa0bb4153808d07ca04143ce859b0b2e13ac27294b50eda152c2a6909d0f561e840e781d92b0a29745e68d6d19de11cc2388057073a2a946b48667076e3d4c51b8d1087fb0bb42cc859707850fae42a811c875b0c8cb7842ed88de041417684eb09ca0eb419e847b085d0eb608282ed09d61e9c272859d0b32166c5a18d351a024eec1d68361198d0eb62ce8599020a13ac3d38d01054e1e740e1805708fa11ec3338a9908ae3502176c59d0b3211bc176857507590bb6237859d0b320bb41d6cb430a5e34aa176c2a7011a0f9422c847d08de04142ce94b51c56263c192957d285e0eb45bf82ed0d261ba21d6c08d02b23cec78d8e651b4a5b2c1368995113d0bb65bf86931b550a9e176846f05da0a9c21b810507d6176471583ad131e38341fe43ad854e10dc17683eb1c56263c1d643eb8b3a166422f82c118b90eb621b82ed020a0c94a1782a7080216742ec96f107d64f441d68b3f19fa188c66283611e350eb620081052de210dc17685d9064a50bc09a86fb0f3616740e381c30f2e10ac1d68bb11a0e33647a5442b820a1bec3cd859d038e070c3cb8ac5169226347a543ad8802041419282a705da50bc21b85d907d64f44b78808d07ca16741d68bc1199a11f4674842a875b10040828325054e0bb4a1784370bb20fac9e896f1011a0f9437d879b0b3a071c1d68ba7173a11f41cd842b86c255f44dc43eb820a1bec3cd859d038e166c6948bbd19fe2d041d68d3c86cb16742cb836106ca340c60994d50df90bb61768597054e1674696859d0b2e2d142ce898485db041417684291c3d0bb6233843508560a9c2cc85970a12142c3d581d90a9e35546b9853116b10a9e21a81050b32165c27282a709fe140c17684670a12142c3d581d90a9e0f0eb758d7285db10d421b810509ca0a9c27f85030b3a16642cb8d3f13ca062c1f580a50d8a0f0c17643eb820a17ec1f542ed886a041427282a709fe140c2ce85971a8a4eec664808d10f61adc24182ed1a060c9479942ed8b3a165c5a283610ad60bb45928c968ad71e740e1840f0d41140e2ce85990a02119c19e8b430a72350a19ec33d0f460f0a280c5090b4a142a27fc42b085f1e9c046879d0b3a16642cd846f08fa34d469c8a9719fe038c17b8ce5085e2ca45de8399097b103c5d1442f8b3616742cc8d3501c633943ce87a10fa636cc69e8d3b177a0e6c408442b8b32166c2cb8a5d08523592153c2a7085e11ec2148a5c854f11ec2e5810509ca10d42ce85990b2e11c469f818b054e17ec215861501490a9e2cb859d08e210d42cc8d3f0316172c21b83eb0d8a559c153442f8b3a16642cd85971aca11d469a441f873a3d2a200c323020909762cc85971f3238cc4f88f9484b338cc725865f1c1d085673f84271ce902360468433011a11142238105011a57cc0de8159042a38cc7cc819f04430b0c46d4215820a0234af98159042a38f47a18039033a08b210ac105011a57cc0ac96cb113622fc1108e4b042a3882110c1592d96227c3fd81ff807207fa051c4b10ec6096a046c2591ece08840ac80a308023a7c77184371eda107c6d48e691d3e3b8c12e80f9086e3db469085f1105620cc9d487e10ff2023475f441fae0e3d3c33b8891106a39a412996548803028c74f8159044209647b38f552d96225c22c888b0da219dc1048f4e8147056411082591ece3b8c08285fb01463d5432c8da9104a1162051c617020a17ec31f887b1e9e0a042058da8811b198c0518ee3020a17ec7b08e9f0cee3d3c25e97070c2a119c009801f1b5251ac21880f90dd65bcc5ff808d02a6389a1e1c7a1054d09661108f6102b210247a78e69007609647b684371eaa08b40d18f3084b339a41e1887b1d3e0964b2a883311820854798422184421ac40ac43c38cbe3d520dbc579030608140db438b871610ba116d6cb276a273a110c44b1ed908562cc859703461dd42b74159820a08b46e781592be637aa0acc1591ba6010c11082151bf9088620182211bdd05662638dfd096a37e42018def045a373c0828159113e20d41928de51ba6140c0b98e0104a217ec30a83c30c790886263840f082238046c6865b044105661168dcf020a1bac1838df52d9e112c703411d8dca04740ac422d880237ac2078e01080237ac020822d096210442018d8d044237ba200c22d096204142708df9283a22ac44c84331bea) (ReplayFast.packedGroup 6 0x3c2c0ad8f30815f041407495f3020a000402581591eb60c8c0578f0a82b313946d040af87d602ba074c0e9000203de2e5806881d3037400080e388923d3a032c0dd0002041407186eb01ee012c27284ab00ca03a40c3830902b2141c79b41878002041427286eb0956172c02580e91f8636842d880690f4656f20acc001020a139437584ab01ba167404e809b06460c242838f0d1d8a24747bc40e9840a3682032c001020a1394025806502b206bc6d04065800204142e581271c3e012c06e809701d200b43618065098e11347c2415980020414272804b02b206ac6d041598002041427286eb0956172c02580dd0b2e079c28389351f863e145aa84c718c503de000815901ee037471683330001038e06e800101c638b40c3833301c603da0c3c0e30002056608480f788223642071c0f7081e10440718159030e010c0008439089e36c430f8dc6830f172c000804b278a0374000859d0b32166c21c829510fe22244548493001e043c210802d00c23de20acc0dd1efe36dc7db83a10cad03de07b811d8822365a07bc0dd0002042432b8e6e81c7000425a84c7089a3ec206ec40301ba02342048f6681bb023420180af112e222c33b8e9f08162e246d440af8002113c21c84d31ed90236224800080af11247134001815e10d40578057011a000420784030822390c71697071b21000600087a701c6015c04681590f3a1674237847d08f603740db811d067a2eec67e8a9501ee34ba08ec057000203740db847b08fa11bc3d3808d02b21e742ce859b177a33fc69c8a9701ef067417b84bc81bb000423d847d08de03dc3d380af011a05643ce859d0b32117c6808d4115320bdc06e819d09790376071808d02b2388c44188bf0b32165c2b680dd1da103de05780f7086e02342078fd681ef02bc04684370c39038e02b80f7011902be02b808d015e038c07bc4cf0405038e0ac80af01c65b2c444887f00ae023414a821481c702bc02b808d02b216642cb8f991c66038c0cf856d117e220c14a8e74815f00042ba80af000216742cc846f2dd1038e02b808d099e38ca057c4b10002015c0468105034e12d471c846f0dd612b42078403003e390ca278e2c8003015c04681590b3a16642cb811d00022f4405783e7096203dc071844b0b2a1d8c0c3819d1c660eac72541878b3a3d241d58f3a81c7165c2cc8001023a2f4404680af00ae0f9407140f7815e00042cc8597011a10d402b83e5023a2f44071c3652ab902be2cc8597000204745e8859d1a7e015c04681590f3a070c0e5879708e611c45548d710426034405780e3033e383a057c08d000216642cb859d1a7e11cc55481c303961e743cb84711ae2084c0688057015e383a071c5990b2e16740008d3f08ce023421a85990b2e166c6b28e11199e3e1420284071f8e36ec1088d7316b20da479340af8b32165c08e800117a205640ce819f015e112c7a140af8b32165c08e800117a205640ce819f1aaa02341f281050df61e6c3cb80af0b1e038c6ba949111e5038e2cc85970002167469f8159011a00f43ce81c303961e5c2398471155235c410986c101a2187c73a40af881e0232000c08d02b2041437d879b0b3a071c0e181cb0f2e165c0008555086a112c2bd857f01ee535c0c380af1a5a357c0718ceb08e611c40ce8a9d1ab61dec48c8911122e200443288e307120a44a478569094a573c2098102830f03dc000857b086a04740ac808d007a165c5e28221045a130c7ca40f7800215ec21a811d011a165c07b82a7178903de08280010afe15ec22584350aaa0564046803d0df61e743cd81c303961e5c2cb80af0d86357c2398471153a356c10980d101c606743bd891711c639d430f86550bd21b02071c05702b2023401e8e330c3e392a057c001089610d402b8159034e0962000c0010d72047402b808d02b216742cc859b0b2e11c45df8c5f0d160bb405780e31c4633cc43f85bf1152124471c819f1f61038e2ce8597023a00042388bbf06ca015c04683e52ab902be04683e5000216742388597023a2efc1b2805701c500862ff87830cfa0d542f0400181ee03cc08e805702b2023401e83e50b3a165c2398bbf1a8a2d141b2800105da11642f7842d0042352432494271a0602bc071d55d0d8502be2ce8597023a2efc4f2879b01c64eb4673818717320bcc7728933182500862ce8597023a2efc1b2805702b2023401e81050df61e6c2cc81c70f2e166c4aa86c31c46038c43f888719ce22a43fd8d47137a54d479c8493033e38e2000c59d0b2e04742398bbf06ca2d1462f80f300ae0564046803d020a1bec3cd81c70f2e10dc01086930002352405789550fe61b0c44496cb04b903de04683e5090610a422c811d00ae056401e879d0386072c3cb859701ee0d9451f8bd9045a084c7198f9909aa015c046815901a2085610a8e0e81ef015c04683e502b23cec07b955d084e3d0a1b2c05702b206740d18e3c85db015c0ac8e4b033e3f3208ec0571412064404685990b2e047421a85810b223554153c4cf0443015c0ac808d007a08b4719411d823a02341f285990b2e116421483c28407131c71e41a7899e023208ec5990b2e167469f80570b0206f202bc2a7011a0f941b28459020a0ff408e86eb00ae12ac10185cb05da0c8cb7881a704410d96082811d0dd6015c1ca8ea485db1bac2c0818308b2))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc79641cba0c6072c24782f12785072e53382f118b1024e2ea81d903c224d404982ab072d06962a3823f0bbd019e15381cb06ba0904ab9855f08fe019c0d241cb8d1606961ae81a508fe090415381cd1dda072c47a89e90a7256220e5c2a704820734071835d034a072c1518eed249e11fc4f48aff18fe316461c8c4b03e61f0c1e280d310f2200412242af89b24a72151c1cd03960d743a24265962a0dbc5d94219996e33820e6c35d0431072e1ae81a50fbe0904153847f06ba072c191828f04ca55f20e5c241054e0d74143828f0b960c9c1a881cd008a072a0e6c2a706ba0904193830d1dda038c0e682af150636220e6c35d054e3cbc0e682a30b72064a151c241054e0d743418286839b11ec35386a50d5609043d687a506ba0a9c2e582b50bc20a8c0e642b58e322be2151c5c70e22251c289429d9f220a1a121c2871f220a3a120c35d06be0d740d2831b0e461a2c153835d034a0904011847f2ae212346c2424186ba0694151831b0482090c2e582b5053a310c79783270cf60c3c6b382c2856b1aac2e5939d0576078430d867a854f0154011835d02c6185ca3e95150e460c6a151c35d288a243a132c23d097109764af8b031905096639081b6841f09941078a4e84af008c81d422d81f22e0a110c0550511030e0618ae283bb0ab463440f180aa2802031c06301e1063e3e486088317172c49e89c281130224208840f210d02269a3841520d901fe25b8bde80cf3a6c161406580b611b202ac6d100ce11ec032804b03ba015423f85cb2b4a3574a5580bd089a01fc2778a0506660c94142407f84a21b4431a806503ba18dc2e58d5d2b4a012ca5580bd126a1c342f086450316113406684b10d720564093807f005a13d411091f70822100c8098061240501960ee808908e2019411681630da218d431b8b5108f60794369839108fe172c2f081671da6096412b80451d3610e49e495a529560f640c58367019a0a8c306818f041a0b1a12bc25708b108b623d86d1045a09662268f6a845b18dc31a808916a21b4c0f281dd072211ec368822d0872095ea358192845b07740f284f90c6e18d42e5808916a21b4c1c885e108f61b4422c94ab019a56940c594ab0962094438b837d06b62b8427a87f683bb112404b408988f607740f2847b2b4a08b431a86370892172c36986cf089a0e4427885e10cc20ad439886ef089215c40228089019a52aa044c22d089211fc12880890546183412b84a715c108b636886350c6e11242e582510da61b3c0f284b10722178423d844d087256941b3818b066218a427a844d282252aa0eec6d11ed5064e15e94aa82e30b0c0de86f6828f07740684131906216fc3f240cf8ede1dd4989409f806a547a028c0c700a1026e21f87f3139d02664c985ab1556156c558408d82620caa032c09920f2015431b96bd05021b4431a82510d724cc47c38a070be20194046803f1cd605b4419880d0136064c26580d12866419c82188672a89026e834840320e102367fc84031ff501962f8841102e2102c8bf932d09960234a19932b25860194aa24099889a11ec11695a480ab015404bc6d100cf0b0c80e405580aa11ecad240558c6e5af4140809703a2074c0338099013601546078e108133012c2e5802d024e11c422a4067812e073c033804b0c6e5af4368863508fe172c00e823d00d6393cade8a05089a10e450683671c3e3cac194409780ce012c31b96bd05021b4431a847f0b96025c0ec81db0246026447f8479183200b44c089f506b60ee204bc04b0b960dcc04f809701360c240b28054813f0dcc49a8319005a079c9e8812705be03bc22a4067835e06ac1b985cb0176051c5a5847120f20a045d5825916a218d423f85cb04ba027c00e801f00ce018c4b280ce813f012c708824f1b86027c016425d975608b212ccbed0ae108b614086370da218d412885cb0d721b4c367847120f24cc47c385f1074e26b441788e70cde191437985e0844303441a19342843306943ef4215838a18ca109c34906a20a12104d0691ab2419a101c5cb1279080616282e312850736143828f00be25120e5c0bb120900060008218838f0004a0b41c38002190a0ddc001067d06de00093a2834f000461e4195800206520c3c0012c0505f600095da82d3000440e415b8002073208ec00111ad041600088d481c7038c38b817d0b1a2be2071c5930f2214940b480e3020a0474227937b086e11b40ad8287051e01ac414416981c605a42c6848282d304742e587d100fe26846fd407f8da201fa02ec05d2af9056e34382088287050c9d5411d82fa2504082c0e3015629f2074c0bb1885038e06182010b96164c9bd81bb12a22fc206ecbeb18ea0bcc62a40af88fe2bf40e28af10e660bcc1ef8ad2813b29a40398b00811b05a408b84bf2bed015e5b083e08003015c000811d0119015e05780dd000202746e08615020a17ec02b808d099e11dc31f40dd881e0232000c001087203740008057011a133c020840f1f3e187c2278fd681bb000402283a12a1e02be02b808d099e037474b8e6e813b1044046c0dd0002038c000808d013a036c6d4409d811a39a420a8f670c2a04142fd81111e0218fc35c86d30d9e3db412885cb05f21784032c64500e1015e000806500ae019400080af0176000404d809d00960414a82815909da0c8c7ad8f551d7e) (ReplayFast.packedGroup 6 0x124219847300ca0202137c11908de112423487b104de138c28495a484df11142238214842f4c9c87a931f26422e2c8f9421585860852091c2c30c65047e07a928e8233047c024811908fa20fc57c411f823e012408c81230102111422482c30c66071425788d90311054e20493148247047caf4832e823f012408f81218efa054c09181210749047e02481190e462bd2058c0b1023d07de0fb90f521b242ac13785eb042e57ccaf48c89011612c4878816d0fd9085e15190f883ef0a9c50090c9050242fc855805504a20e840fb8217017e43dc30a859f21da52ac41593bf106e2994155c2c518a507de86481c521b243e419783290e7e011c0928a6712ae07da153ca012156015412882c30bf218e430a90ed042e020c20190ea842f20142e582171d4a12c406885d2854743d420790eb0546132422290f285471bec87a90d9081e43ac2f383c7088e10cc22290f721de328c879426585863e6a032c06100c9096e02a82538bf65ad2119c615022d088e11180ab1c81088e21b879314ca111c245919e84330be4118410f9bd214e434b40d98be24b8200bc61704321ed47bd801f0f6a5b041288017005e043c06c8e9702d6411a046d61b2185005e11184b1002e57fc017808d0989088e2fd8617022d08662fe8116806f010c01b4041808200fc7b441ff8ae60cf20f5c5cd0b8a045a0f4c2d1022d072e5328632837f0b0c057863280b306fc12881cb2be6016486b41cb88ee432a0dfc4b11756432c0df81170c2a100c86641bfa19617ec26690d680b317d42fe96e3022e433c30386170c2a1b6c85d90cd00b213f444683f50816116c0018fe4832b2b5c08f414784a212341e64143807e3672010c3b70f060be4010413b8bf20a3a08bc63f00aa18e2041c44901060b0c09d868b0107111c08b844902761ae402a8083015e257481f903d201240cc7f28f5d28cd04ee320813b02830124001872d01da07aa09dc5fd00aa18e430b8117089204ec14280ab058504ee2fe80550c721854b1f8117089210cc2228141027655545d581bc82834efc1be83c91722120a09dc055088e11143c885fd0c72185430b963f022e18940978a65055a236c6248a6918b631f461d8155032904be17081e11891045e2fe847f0742190431c861703d10376132821881471fe4406819f0275026e02282c280a71b4c02a802300aa014c042c5fb179d014e19486d100aa1aac02980f1205a021400f96c102c50216164966f0639014e02a8a0102c6015481686d10d5651dc2fd830f100e0b0c02592da807b076c4b34033873e206a007c5f1070900160078033086657a4258844919121114223802f007a00fc02985f100460944735882b105e2224473800521c6437c86390e11d1e345c22d800321c900160178447001e00cc2228c89089257a42588433007a00fc0028053a1ce4bcc97c92ff022e0212002c02f007217c40248311279e20cc417849511ce00140cf811725e204bc68b80530e5a4bf201ec03d23c5003e37d84330892111c019802f001e439c9798039088a4bfc0cf89cf0ff220cc47791e8801f111401985ed089200bc00790c7250249f401c819f0135003e2f6800f21c64bc401c864723ca4f3c17f882b0d7a222497e85e308b6000a007c0a321be003c3fc883311de4782007c19f0072135c059800f10464782051c76f0bda4eac47588ed0ff220d447781ff2151026e3b78142810b067c04d403d805e045c8f290a913fa05048f040338066414c2239305005e1114980838723d64a1c01e825104d6020c9814033a3d600bc01984452602021498184490bfa43a40cf843325ea273c3fd88ed088e4c141c38b8b27be09444db8fba810b1114980802f0bd609c401ec43325ea112442290e8805f00bc01e844522c500f6017803d089645b201ec02f007a1134848403d810a3fd401e80fb0cce029c01e80851fea0e84051912501a2100c7e5811122c9028e02a8b8f229e0b0c0e5403d810a3fd4333803d004502161f280dc805f45a4892914f005e45ac1358085037e458a042d125229e00bc8b5826b014642448b4844722da2e2c042402f828e45b4223802f01ba3fd20a3c02f1fea453c89280a3212204fc06e80858866459a017d14f0146021401780f5858602ba017c02f22ca453c051909122d202148b691250be209441408e6d171644e4415916700b2183c41b84330466376c8b182c5228e03440a3897b0c0212c412d402f810a45b48a79125014642448b4802f2e0e09445c591668147113c224916922da453c89291630086028c8b580f504d64fac11140a3a2c6010c21c91670c8e03747fa8b892272094c068814701460b3a07ac6bd01e9090630a80be810b111c011825101090736aa28d50810b112c227843722ce449484891630bee02141c240f58a9210e48b3403d84a203d48b1803d22da45ac8928223080a20bc8b288e7050e21ec8a78d1722cd03d68b68433088a459c8b4802304a22e2c89240dd8822458a05fc0f500aa52a2057c1cd017e2fac06e86b9015e14cc70d40bf81ba1ae47b180af839a037405780bf1f2e09041748c350a6e30e2120c0af017e03747cb8f8d039b073412080dd20c60bd47ba80ae84833e5c06e41cd88fa037435c81cc81bb407457e80dd039b14e470d40dd88fe3eb2057c1cb08fa072c23f80dd004640b41bf80af1f4e)) (q (ReplayFast.packedGroup 6 0x3bbcab482dd05b6120c3d28cca86372b0c1b68ab8862310e423642fb8b220bea187cae50a7207ba17dc0cd2aa90be604d832f12c60c9a078d54f1c4a5532034c2bb203900ae36986d104061aac80e805505760a6c0348f092d7a16f4196901d0da20aec14d806900aa008ca8a82c30892080c0f4847f0032113417f82fb172a58a4ad28fb509ea03c401582f90a663dc217fc4b11b4212ca17dc02308fe0794ad28fb509ea282c01542f9959a2c9c1ce8b6281e33b9c8f8905b04d21fda034c6d1203a0b0c066901d03d2080c36882c3057611240348a5901e20a6c238884f089a1cbc17c406981e2407436882bb05360b0c2248055040607a4034801908e2113442782fb129e41dc1bf42fb85f22cb485642f98c460612101c3210bf61aac33a80552d7a32f49d781d32a260dfa0f4d01d00aa14640f587d10d120b0c15d84db0bf602fc10181e92d7a184c3aa95b31e120dfc1908cf685db52ac4a48af484571af47d040658102019424140fb964a1222079d2bd244a0bb488f803b01e60e8407d82f918364d2c4d6840310664d7444280611cbe55f411542f9828203ca07dc0fb01e70be4079922505da447c9b9800910661fe4207934b0866280c9b342f9a6e6103c204934b0e0e4d72176c2ed26e6042474d806108124d72176c3a11d3601849ae844908064d2a157c6131e01077637883d6835f532c53241aba5760abc8ad40e9ad1a09dc1359016817702ec0d781ab06e6172c07440bb819a02ea0d9c73b0d5d02ee17681ab035e012c338806906fa012c1768069036606bc0718221089e1124192814f028a2be42d887a512ae29944d381dc80d3008c03480cd089202bc6f8406980d254543204069817606bc0d585cb0366012c1bf8e31063e053c621806906e642d45e587a309562ca485840698b9606bc7088165061201a2176c1b30356571a131d5c504c500b6016823912ad0b8e245819885bf01f458c42198f060862168c0130df10b261be832e858f1f14852406d83b201b215ec0350939027e021809e805300a424f42b58a4a246a153c34b06ad0a8e1f288088437086c3c24025804a11420bfc5fb082d01b60bf806c8543172c49c428b8b96262a137c30d06a507beb238c2328560a2c0f78de92c8e11f461141ef981a591c611826f0b1a2ddc0f7828b184e1f341509647184609bc2c68b77181a0e645f78e35180509be145826f05463af45f796471fe2308a151cc0d0516309c3e68ae703ea0a861e28c0d0516309c3e69647184611f42378a5312463052145d64708f6308a137cc2b16ee58a423e8c27181a0e7c529890d08de3052132c4cf005d098e1c7906e809f034c0fc87cd2d520f4c4388625281a146c145401984de012c1618015802a17e4023801905465ad200cc015008e098a00ac1cb008e013c00c801500260a3c4df93ff0292310c34994ef08963f643a6942f08de364c48741cb8026006400a81492c3609941508013003200540a481cb008e012c153828f2d6a17e416142a7821e50bc6ae42658396012c13282c28547015414742a1839609be027804b057d099634581ca84c717e45e741cb82a209bc13281c50546072c15087d715f1072e137826318a2376413181ca854709bc13180af00aa31446ec81cb8a62072a137cc6104cb532c057804704c60a3c02a82650e36149c628426588fa02bc023828f00aa4e5c131c263285e004c00c801502922be2131c37d015d0926580853918fd08ae6ca918709a24d2a10bc2491b5907de0fc82f70231073ea658dd883973d4457e41b98f921f1462b418980aa0f8a08cc7c32dee0932085c2050b1606e2049ca43087201f41908093090601f41be84af0c820ddc1239102814b1e94b2d40938fb2544c15d81cf03a2024c4be85dd0da9024e63280be80fb0dd4a65407b80ea01cc4bc4003823201ec27384ed089206f4045826f0006111c0df82c30c66094446d81710de242542f88e6b105e239c0458d17086643bc0cf931c80f7112422382c300f601f4383811909c601742858af680fb111c08c807b09d21e4403e8109012658e47b5409388fe2d4a03ec42500f901ee22380a5021220fc03d84450c6501ee02480a50232111c13780030212008c03d810b045620fc079808b28de13cc23e8433088a024c2ac849b1f35029622380a502a7112408dc4450245029608d942b088e046463d808b00fa0d741378003009211ec27984330892111424281bd037e0b0c0b8825104fa236c5328217014a42541628b790d7a128c01f82fb18fa1184638411b80fa09bc0018447023201242e5848309e611242228215037e0b0cb80827d0c6606241329487275d0296a15847b0892085416189570395024e991932121e6046c98e407d888e046404984e909da1e4413780031256138c02485cb00fa0074030805f014a28141318c151856307c1f8931b26321dbc98a407d8232024c27484e3088e55f4084845d00fa14047b540a584de1592049c0490126008c03080a50101024e13780030126008c052826081270464b09804904de000c197860309c2139c049808b0976054c37840938b96281400e809282a7022c08c81f72c260cbc27384bb033e054a052c26f065e180c024811909c211f403d807d2b4a024e2e5844108aa142405281d10f56024c193407d84de41e403e411b8bca1af408d426f84de) (q (ReplayFast.packedGroup 6 0x2cea001c003129905ce30a80bf00c201f4abe86a8808701f4abe4009836a4154004844720bd002602181090bca06d482a81731fd240cc35e900d001220bc47393df086641620dac3e50086354a0b9c173089241520b9d00d00860424819826b089e417c0b9882f11ce10e468b9058808740340da86b90562015482f9033015e0b0c2249055008610e48479058836b40343208251036a41541109045206609fc80f833b1066221403690610bee010c0f44221a01a190412881b520aa17dc021835d04a641840b98833110a07a626683e8836b1124223844508663fa482f824320b5025e22682b1036a4fbc04b9566836b1f442e58961036a1c542e5896104420ac41668bcf174906d60f481b4844301541588ba500aa11c45a88449233e41e4a42822085db08140c1857908c50af615895c8848f10dc1234295a5724aec3b792b2835706acb33427980064034205841523de04f4084424397164162084c10904f2354a08fc4cf01a104268f98279261e090c053811f25a6006c01182510212034213cd28f08664c7c121800320ba047c969801b264e04fc8f94243852a43d208fc243261e047c04584cf1d2e47ca121c2bd08921114990800306ba43d4219931f23e609e45c5411f84860bb408f829588920a5498742ed85da0d7413c844f23e6111c98785f720ba43d473688330ff210dc98f809105264a3a121c35d00fa090a176c35d053b008c03e829c857b111c9934295a51e47cc22793270bde113499082bd106622142638294857b0af40b982fd20b90b668e6840923a90b3623d94ab08fe021c02a82b104c20b0a159c31b1bda121a03cc22500f220c42df85a285631a2c80e42a788864d542098c90816317d4058429f80361c8a126c4a90cfe2d72101c44d296903aea7a80b701ce03ac0ae9574823b1c8408e41db80fa0fca018c03120de13447fc40798ee201e20ecc01b0c9d06e683c850e81d303a491041938f9a06e462c41858c5618bc0f7415f803e057c22a417f851e07ba0b7c5f1279d058639a87390e7a06da0aec019063104ce7578a4a822f1cbc226801b02130b0c64f401182120184008846f289e41e44c1401182124f24030957d01b6172cad28d5d022e1c6438887170022064c09984dd02ba178431086151305057606d819303d62b446ab829f295504ce27884590936198ca4b401182120184abe85cb0db200442258ad109e241e4310850508e217843ee830a822f04240308828821752ec126410982120b64a6540c5813e4f3a056c6470159030e59d85211665024e0ad884d05a90216036808480f317c4766406d80f21d6c03c901d0c820df404985fb022e01b430a821112d60612049c0790bf6045c30a85cb0126112415994ab2df2140457b40938bf6045c30881eb02fe139c7064079818611ec0618093064a0c842fd81170c22185430985cf04225af4036801b0586032c062966f130e19d44ab807903b604cc3e996f915c20612062c1eb0b9617ec08b861500362cc416180cb13ea33ec049821108920b342b840c38216030c00d80c50585042e049805506fe17ecb5e816f03b201b423f820d01860c8408b86130036080c1618b3101960a9a049c01b2856024c16140c38036030c08584750586024c00d810b166217ecb5e80c300aa0b0c22483250422172c0b78d9b1c61042e80e80c388e6042c32085fb2d7a55a408b86110c2a0844061410b8c820df423785fb2d7a55a408b86110c2a08440f585cb00360b0c59884730196112418889f501da2fd45538a730a3a4dd2061c06d1786030c5cd957b0ae1030e19285fb022e184430a861303d6172c00d812302fe43ec2848af680db17ec19285cb2d7a01b402a951506fe05bc0b0815d1376359c176406d8bf6045c30886150422172c19280e30eee030c2c882b12c260324188806d0216120a171c01b05850b7606a869b280e52fa020c0412251096e237843080d3006c034408584b6021206cc5f701b108ce4b484b3024e1cba062c0c50905025e0f4805506be025c22480530da2015435c8763004612347c38a070ae24cc4133900083f72d3c29c8d608347008ca77413d8bfa08ca055c0ab00ee01d451240ab949a01cc56f40598022006e03e80aa8023390400d894107920f2c3d281d30022016423986810d221a2ca0c8b1f0b9204ec0cd9628827712349c395490aae4eea008c01112821a2c0118b1f0c823eba078c6ad0b910046008969508e203c207dd079233d03c600d8b1f12821a2c2da4059963e006c22389410d16120ca0c80231322556c1a6401b80222c7ca5540118d162c7ca9d83c90796074c3d280110db21722008c01107961e941e481d32a76172c3458b1f086e01942e480471306188417c40118276111c00887d901c9004609d80110d160392008c3d103a63ccc09d8b1f003617342ea86530cf207ac18580110b9204f403583ff0a0a355a00dc13b03f61b44238816320f20d3200ac48b00aa3c04b4a844f05b2112c7069555086e111c30b84b10c2a184c308801b0bf65ad407884f10a12005407d8065285e015412882cd09762a7c31481a300b2429a078c48b00aa172c78096950bf6006cb5a844f05b23834223844b086e4f24aaa84b10c220944272832701e2587424b8e6707f207441e48c8d0d761c9c3b040f181e20f74b24401b80aa111c00d82e285b7) (ReplayFast.packedGroup 6 0x1b6402c95a92a7a078449d40f185620d7c348818b100a0abc36c8d0901e1062e1588691021e006c072801b042e00448cf410f82760ac400d86410046043c02c890f25061054818410f85620164087413b8d22590c0c5801b1b2604ec1439537047e355c6058681039904ee011801b088e1a046f8813b2ad2018a0d2c01b050e0694aa4418b803617e478086d903d62a2c30b8e6103c20ac41f6415d856242f41af410784f247b2050c2b112f90266598815c80c7018c0f1801b01325724ab382e5015e0aec59880a1020e097c1e1818b17d256dc2dc8535041d062e03181e305ca041c507818a84bf078c0838a0f05ca018c0cd818b891a0d32083c1e3015e0b94031809901420dfa052cb8d0eba0cc2050c01b05862cc415d95c90fb25c0461086a7014a56dc1908313062a18140c5409987d20e2c1da942b01320ba417383a681330f341c5942b083e097a031c64105d6078c00d83e9015e0aec1618097004611ecb1482e70da61b3cb6384712b660264083944d00c6028461083828133113421c94b501323352175c0af053e078a172c0af03c609ce00d810c83c70fa40f182e703de0bbc1878b8f0a720baa0f1c1e303de0b94a158b8f04e50b960f181ef0a720f0a0f1c3e905ca078c06085390185078e0f18b8f0c81078e1c881e303de0edc5c780c083c70e440f1851f068650ac139c41704bd078e1f482e903c650ac5c783a683c70e84158819b015e2cc4139809b298a078caee439187d20ef4172839087d30fa41f5c5330a6a2c421f4cf5f08f60fac1c5942b07d2274c18c43e9871650ac1da83eb08420bd41f48b0e8843090c20fc5370769105e29b83cc87d70facb278bf687d750ac23d838a87230e441f541bf888a06fa203c4330f260d7a1a4c349061d1016194815d065d0d261a482f716dd0b5e00482770211027e34d887680830b5c49d4037806e027c020407d80fa21f210bc07d042d100603e8cde826701f409943ff80fa3232078c07d0b9603c2032c07d00c90ff603e951087e701f44e0410f80fa043a01ec5cb007900862e58020844701f4111409980fa0262031c07d00c50fc62e58d66813b01f404e420f80fa083a1f6c07d0b91017603e805c815701f405540d780fa035a1f5c07d0e550fa603e86de87b701f41ed43e780fa20a2130c07d04c10f8e03e870687bf172c1f642b58b960ad2094c07d02510f7603e8ad483e301f40f843d780fa297a1eac5cb13390f462e585da82cf01f40b343cf80fa32521e6c07d1865097e03e825e878f01f481241498b9605221e2c07d13d10f0e03e907e877701f452a437180fa0dc21dcc07d09410ede03e8c00876b01f45b2438380fa0e0a1d6c5cb13c10eae03e8f90874f01f4b2e43a580fa37a21d0c07d151d0e5e03e8696872b172c4b7439180fa21aa1c7c07d18a10e2e03e86a2871301f4538438780fa2a021bac07d14b50dce2e595bc86db172c48243698b96252a1b3c07d1e290d9603e93c8840f172c103435f80fa120a106c07d04190d5e03e8a2486ab01f4516435380fa24ba1a5c07d1259020603e8080869301f4519434380fa292a19fc07d14310cf603e8a84867701f4543433380fa287a198c5cb0bc10cae03e8a34864f01f452b431b80fa29ea18cc07d14e90c2e03e8a6e85f301f451142db80fa28c2136c07d1545096e03e8aa084a701f450b424380fa286a110c07d14f1085603e8a2a83d301f451341b580fa28720c4c07d145d061e03e8ab682db01f451c412f80fa2902088c07d142903ee03e8ab281bb01f453b40c380fa2882060c07d1521021e03e8a92809301f4514402d98222dc460b8299180d001e93c91cb04da40d2002cab91fe22f22001c003089a26a42d685af00fa11ec237844b0b12160c7068ed30eee0f3c1618fa114c23dbc17b919e800701f40438005050609f4003808100c2016c02482e100060304016404980fa021c0028283003601240f4802d2be616e41214049800a006c03e80870186062402440c3800a01f4003808100c2021c14180c18892467a024c07d0f4e3232001c07d010e001400d8189000e020402d806104fa0a0c3d382e105b61e940e2829b1652000c65c8ae0805b00140f495f30429001e0028045009207a2002c7a700fa021c1668005018600b400387df2a6e2992003c07d005a2b4402f957d04c2085c0618005059a1e9c04386fb01f654dc54081c1037a093473382f70e4e29ac06e87bf08de0044060822112fe1a6c0cf816d030e1cdc00340fb80fa0b3464640c3818600b62a2802c818701f410b8ad108de03ea016c7a7000a00b4166807d2792021c00a80bf03d6116423784310aee1ddc0ff82c315ed00b6166807d2792021c2e5806f008a098406d802d0c4a0a042fd81eb046a27d412e8a8103825054061893f0369001603e808704a20014088928124f2131c3b04005abe60012088c07d010e11bc088801515a241e45f34111859a1e9c03e8c8d005a021c22c8253050202fc0889641058604ba129cad110f62f9a016c2cd00fa059c9e480870b9601141309641005907a6192807d010e0a0c00d87a7042a16e40f482530c16048c161817112d608ac084425380fa021c13e82e10487006c09182c3178507a600d807d27921f4c0f44215803608520f4c5d92a4207a2110c5a90806103c8c741e988b20ed412d41b59a2a)))) (q (q (ReplayFast.packedGroup 6 0x2b840168931031a0e4c14d84f5007900b621c8055005211241ae82b10d7207bc016800902124a940d2807108263ab201ec147054d00b62388097014e01541dd8b6d16d6071c01e802d01aa14cc0c78c08807b0154158966f00c500a602980290892058c30b80bf03ca12c415886b9007a40d495091cb253e00d403c9288807b014c01480e103ca12c401e8e97201100f60338097014e01545c7890f05660dc4367807500e607bc099803d17ae1f241cf8e2f031a39c4743887115b21afc43281b681c3014c22481e509623c92029c05500c6014c014c44903ca37c402a902d057a05540b18063069a028411793872a9201ac2e196ff2a964f44014816507e203c206dd0790ae1015623d80e12b4a03d402a82bd008a0d9406d837281c303d4224847100aa03841a641cd89020d320c7c0a7012e063cadd8608838f10e410141b98eea40020cfc439266d03d623d95cb295503963f7887b0511036618289b0816704d4132816b0015003e011808e8017023c07a800b0166008400782c317120b341af956924f2011421c813b00c902ce07a91dd011e002c001847b08de3c1496b8b89246a49e45008251285e200c10f882b106e314c16283fe80771e940ea400fa3ba02cc93c80af050248d412890db00764b2407292e101b25954007882b105e4b6441b87f52e0e496496b82ab12f50396010942f01d9003e20c86670be259540078459105620bc0c8819d1112239c01781db0b060392059c3f7005e10e496c844f25c2113496e81432591002e07a808f24f24b7c0dc92e10d7a47741358787053a00bc01f8e6b105620cc41787e10ff2239cb068d170b764b6421c843521b64b740cf809301664b8c00582cd061e0a1c43d92d700060d7c22d83f509f656920dec64704d61f04b0641b9837a0084a1782b125be477431581b9074906f615892df23ba09ac18781b9850e4b7c1358787089e112c21b90db25ba4b641c2819f075600ba07ac0f5011d024e3b7809281eb050410b408f811e411c7c0900b01ea06e482981bd1fce00ec333808f208e11142198ced08a6412a0dec08f0892411a07ac08f208e03d42248fe681eb023c82381bd20962e2c07a41bd811e10cc82340f5888a4132049c4d70125023e07a90510896402c04790532b464132047c085209e03d482882b1051e26fc04740f5a0163a5c07a84c7209903d60e380f50379071e2268fe71c46221c41a9467201503d61f286fb089a03d40b190530aa60214142808f209d06e604289be81eb3f9c333900b037203d481841b9a08e0944b2a80d1105622240dc8085037b133482941b98bae21ec83c866d209506de3a586c882271a4c08941a58dae041a0d1c5f30981064e35c819283330ac40cc418b854200820bdc0590585007600e82d082c30ac448440f381e6422a0aec2b1068d05561589566827726ac0314131873e05ea094c0211ed504860de86648147190409440398072028a089c1130041047616b8dbc81db0ac4a7d40e5808e0482049c5f128ce04c4a5c408f830a0c3a01ec2db00ea2ba2000c46f0126000459d8b2f0d72030c2c1803d011e027c1f78fc8812707fc59a80010fa62cf43a48b3b0f461eec597869b0186035406b8ac302ee047424293bb0a1a2c5c0aa83b10e42071a000cb2f0d36030c0ff8b3527ea2b0c0498b3d0f7e1d242c18b3b01ca59d424293bb0a022c5c1f780011146215a049c0c303da2cec46781d303a21ae43948b2f01861f141058adb0126023c28783751d821eac722893a81271f1431588cf03a62cbc34d80c307de41e442b88a1114a23c404986c1160a199c1b482e0811f384458b83b10b061404242869b018603540ff8b3501da035c5618177023a16c40e8850f16761c7431587c5013e25c40db82dd11e21504205808e823b07fc59a87bb0fa62cf459d874901ca59d2076ce11162e0ec434d81ff166a16349fa8b3d16761eec3a4862b04b100f63d287a306ea3b04066937f007a0eb40dc82e081cb1a6c06188b510de228c42b83ef1c222c5c1d8811c812723e406189fb1675015e1d983370672024a010c02101ca0ac40cc805701ca0084158969501da11acaad40ed80ae039401082b101da01643ee801b050e0ac47bb86cb10c204ea076c0e50036250202bc0e505623e8400d805702c202bc143823705be14cc1fe40578562006c02b835f088e03b414381a281db42f4072802105625a540ae405781ca0ac40109695003602bc0e2828706be0ac485e8fbd07d9008601082b10036015c36c8a8b002a0d7c1f680ed07ce0ac40ec8057803619f4346802101ca0ac41438057038a06940c5806b12a60f7c3ea94fa834b0ac41af418b81ca0714158801b217a0fb428a81ae80af015c0b0c447233d015e00d8021050e015c147806b00360f9a02bc68d01ca0ac400d823104321bb41af86b504462f8c02b402185620394057867d0d1a0d7c00d86410042066c1238447034655243108e8c80430ac432080e506be0c3c0f780af088e113c21b845b0036112c158818503464a0c77b929d25664aa486984690122008495d81d710fe2224211864b0c9a05820aec01b2c4e091a09dc01b050e0694709410f8562006c35940f1841a583c0f340e58d22016400d810f03160a1c078813b05623574ad4823b047205741f089e301ca010c3f5418b81e2043c1588805055e) (ReplayFast.packedGroup 6 0x4441a583530196085408180c301ae05541cf8e2f1ce60f4c43c88710cd619a4452940d10ca11bc17c80df1c12546414880951b0e1fa4199874702fa1b840ba4103827a4efc0c496f504a60b1c0e481b481fb38a446488df102a231c43285670e960e7471b80fd28760c0409a86fb0659038607082db01ab013406a40e183120384080c52103d103860c480e1042a07fc296835681c302ec46581111b8a0adc19940db830615f4a8581d11c92081a05dc10101c60cfc16d80cd05c62a0c1ab80bb0206162c71580db0092157494692d102aa03840b64103867e00843914101867e03b6066817a81b7036c19980bb018607a419f80cd03121bfc0768e2b009103b62ae810b1241036e06d833e81d70d74070c713070d036e0758ff102aa02ec06182150ac64ff205dc0bb01ab0854065c533031102ee061839b06663fc419f40b381760ca2048c7552859014e177869d109a23e448a80b30d8d01362c487d301961a4c3c7874f2a4232e42ec838d08de02442d881d3009a000c06a824120f20b8402940d59e822d2a026c7d30b62074c06586930f1e1d4465c85d91c6a0e34237804d01aa117c22c95b305c2000c06d40d58ffe032e0488af4814702bc05140c78c6207ea048c7170121027e170817e81230244026942b0b0a1f4ca37838d0f1a062c00d8437089e1a343aa874f09f2054404f81611f521a3433e801b02260f5204fc0ed0f1a1d5400d82b50dea08fc051409188de16143e9946f0f1a006c3aa874f1b263ea2038cc9f02c5013e3ef8ff1121e1f7c0d2825d0d3a0e1c06982ef06ba035c3938e35009e0b4c1488d870122029c0388177163634646bc839f2bb1013e06b869d01a60bbc426940d100223c4122810310ee01bc859804f1675024615c87de80e31a7406982ef076605a408087fd1002503447c82d510ee0cd46688cc10532335a01fc76f007e06542df82ce807705fc0eb942f2a5900be071802f285600ec03881870122349c04f865108de352a04fc091030e01cc1ae836b06c207bc66b809f1a962dd4659869d282a14fc059c6252b4d027e0c3807303e6148ca098d6f0ffa1c4c2a3940d026e32ca038c539007750ac017820501c6038459e82db16d21f340fc846f1692162c105852101aa027c3288ae916ae23e41ae83631002032459181010e62029c6a7814c805f1f6c03880e3036e07040e3803b005e021e1028019028a07543d294a2807708142c3955527ea548c063803a805f00bc07181c7035e02cc17b82db010e09b2059c0e3035e071c07081e5010f0dbc14f80b2805f038c0e3808b077e0a7c017407181c606dc0e0858b00e2330c59483792abd01c60718087019611bc68380d50d36071c7f88071075e033459e81f3036e0b140e082510322055c10c8e2b1a3605e428b815b034e106c20e8869114e119462982971076531c43683a88433021c06a81c7019a08647158d1a84332cf40ab81c71fe201c41d7808703e605e40ad885f068206ba107c2950071024e7f990392012024c7f24203a07e3fcc9e0903483f706140f140298052101a0ecc02903b107b6014840083cf00a41ff41e5805207ea0f1c029061d0786014822a80cb00a403241db80523e820ebc02905bd073e0148ec0838f00a41f9408d80520232089c0290225070601483da814700a405141bb805220120dbc029079d06be01483c6834b00a40e0418f805208d20c6c029074905fe01481ae82db00a41cb41658052073a0b1c029071d0566014838882ab00a41ba414780522eb209ec02906a904ce014833c825f00a4587412980523262093c0291a45047e0148cae81f700a407d40dd8052037207ac029195503c60148b3881c300a45b340cb80523492050c029196102460148d808073475401c844921a64aec048801b0056519c065883111ba10ec18f92b30c3249da01cc4490122006c01591d521a64aec8ad8b8711de1344065883300720282065ccb5255102ae95d87710211024610b8090814310ec95940978ede24942df86ae812330144df817e80f3034c0f981ba80e300a4671833b05ee33e2034c02906bd019e2f793d71201015602a802900ce2edc178812e80cf0bd4179816c80ab00a41a440538902018a01ec0290c8100ae01e903d00564a7c02983e3254d014e01e903d00564a7c0a08409257100ae01e903d005a014c95e802b096a131c95792b50dd6049c0238d6b02b100ae0148055250a014c95e91d7007a40f401585fb00ce09542e8923080cf03448eb405580a64af4192802c80a700f481e8053250a0844015405380a648c4266863b23ad014e01e903d081e008c14092b8807b104494f841508164ae409e92a6805b00a4016903d22ba104420a840b253e4ae495384330892111463392ab21aa4ad412880910596475a016d15d004600b495c803d07c61024953403da2ba008c01692b9081e4a7a016c2510282475c08f929e8057103c95c402988f604a402a802303ca00a4016803d08f600aa01ec47b005a00a40f580692b66015404b8471089201b422681c71fda13e427a9629063e3724a268cd4805b11240148055089a11c4016805306fe0d3401e831f064213e439780aa80a7112402a80a100c637c2016c055005a028403184491be100f65bd8dcc805b11ec00494ab08e2112402a802906fe0d3483c844d08f6025c06680bd0196)) (q (ReplayFast.packedGroup 6 0x54fc3d283c903a650bc03d817a812f0cbc0438059285e002c142823d013252aa043c32f00160a3c1428617010e093c4c784b100fa09440f3804e811f05fc2b84087865e002c142828f0e8a08f403e809902fe52ac026822880fb002c0ec4079a85e1894019830101c216cc03c8291285e18940ed807d0d3a50a4a0688f103b64e5412440799b0e076c46d807d0ab21a746f98c3f18ee2bec637817700f1020606887f726264c4429e96d080e7093c052801f2d2d01be1dc8623131a01cc1044061869e08fc186800b072a366c03080bd05823aac21e84590b5e083202dc00b00b500fe950803f253501861a8836c80bf031c0c640078016001c02dc26904ce023a023c00b04a226fc2fc810e8087002c8018f8901e500c6005803101a1009e161812302e20784090400b804e111c17e800500de4efc026800b0102010caf9805f00b611140238057855a0922013c2fd000a01bc9df80810016010c02f805b0006011c013801b193e013a013c00b0102010c02f82fd000a01bc9df805b008e11bc001806107ee01740268287004e06c40cc80da804f1a3c10f882f11ce20c446e882b106e00149df81db0962160c0a780d10ebe1d8431480d711b6432c76f80b1004e1cfc2db8765012e1dac0cb869d07ae015c0e1406f801652aa023c1c5013d002e04082fd000a010c1b2806101360134a158003008e263c00584b100360a0c1618449009e25340f3966f15c1013e068802b254226647734047819a3fc4043964880170204021805f15a20bf4002809b2856000c0dd81eb00b601741b2804700de263c25880d1001602a42fc8c81031e013a054c00b28560074027966f1f51007600e826f2bc9026e040804300c2016c023806900420d9416183110f620f62040c0a905fa001400d837d0102032c0a9809a814f14e40b2409ba956000c70e8af48103020413980a881030bf405380a90136000c70e8081000a0df48cf811703ca0234560853905ee096a040c0810151026e002827d00d255a404082e3008a10e4032813b233d020600d806101360202058d29518a648aa054c0a900060cba054d4ab014e098401082c2814f0bf40028283065e0bf400282830106005400180112956025605f861306ca0b0c02283d880cf066c002c1ef0a7258a4a1581e300920004002890d08de2b72002c00115a60134574839f000900ce03380a90066324c29c8b0480cf0fac7af403380ce00cc1f58b0c80cf00cc053809515d6019c019804901d6013406e8b12814f00cc58840958a5a15a2019c033018201340644033818203ac3e680ed05ee03c404a80ef03520e7c2b08177053221e40fb83a3014e21bc29c85610e9205dc2a18135073e00cc0588583212903be078853918720bec5cb409581de03b407581a905ee07d43e6853912460252078c52f0ad103be29c8c39172e0bb465440ed8a72088206ec39f121a0372075c12f0a72047a06ec46f160d032629c8cb281830fac29c8cac815300cc9df8f58814308142c580c9029900ce128803280f70c440344033806601dc7ac4033818201ec050803300c6008c00480a901d639040768ff3033a03747f240ed80660f240e883cb0f46018c01190310b4e14ac58595850b420c0c26f828d207103ae0bd900901ba3fcc192844928e6502a06ec0090342113481c40c1806603b403d40a1806650ac07a80631eb232b431680a080f73d6403d8075064d01ee0ed8c391eb218b406040339eb201ec06e862f00660c640008063009207d41b5846f0f2a0c2a06ec07b1eb218bc03a80c180c6028601e825680f7000401980f5009a02843e18f5901ba01d4031812f06d611bc4238128806700cc299811e806714ac258803300f602a629a8abc80cf0bec55e403380c600047ac803300ce0dac5898c6d15d5019e031800101d612c47ac93fb10f2200401985a7004200ac0fe87cf00ea0304317827b01521a8411386990336019c0418a01178d03ae0008063064e0bec195803318da0c6a06dc0830c4a0ab422c89a70832036a041c141010a020a027c04f1f5103860dd8fa881bf0bc417b81e281b70794687826d1a661f3416e407780ea01dc02440d582fe00aa065c1650a72073a061c1db0536051a03dc07b03ca0bec0ed407b8186000406580d501be0d7417b888f0aaa01ec3c580a72aa901ee000835d111e169c06d80e300f5037e17d894081ab169c06582fb1f35032e2d380210e462be2061c5350091030603a80fe80032c7400080cb0182013469387bf01862cec0f9846f04163412000c539019614b4595852100022cca065c0f10a72049a061c1ef0a722b6a05dcffd0826466204ac46f1935024635a80ef062101260c4809100920b6c0268215019614a41ab40498312030c05d80d7012a0124088839f01aa04c47178873276e05540b681b506ba1c4c08040d581760444061839f012a01243a4818901ae035437f8c4102323a740f4815501d605b2048c09101c20d5c294818881ab025402480bb0222156c2b08215009a0b6a048c33f01aa024416d80df01c350ac10a40df867e035404a80490e9202ec09e87cb29e6090c34e83b302222c8446388cd020a238c1bd825303121c8438f81b52ade07a206ac0bb02223d5c10a81f1066602ec08880cb05b603f409e40cb98da0cfa04ac33f027a035416d87bf01c2090c34e853b0176) (q (ReplayFast.packedGroup 6 0x5c005828f050a185c00680bf0651005e1288025002e0df400d800b01a212c4016802b01961c8c017806d1bee010c0e58da0805b1044012c02d00360094005801720da00d4128821d1062237400692c7005e01b49a58031009602cc988844d26860bfc3b940318036005c012802f00da4d2c005906d006a094410e8833101a00349638fdd230d00be00b801b004a002c044402d802e006c0158025001641b487f80f9006a094410e88330ff200349638293140626f45dc9339005a01b413f934b248e03641c082c3288d00b600d80250016039400bc251001a002c00b8325005a00bc018804b016603442588da12b8900c60128017057e00bc128800b005a0c941be80d1019651ca017c251002e002c01680090b3e20c446e8325004a0034820906f0dba249c258802f009602cc6d08262805f094400b800b005a00242cf883111ba0094192906f001a410436e8927057e327a016c41104a200d4ae6883111ba005c192802500360034016804b016610e422682ff005e26649a2933b019e114a017c00d25824c4c546899a805b009400b802f057e09fc12883250be20df400d8031005a10d401b92a1220204fc99d4037993e2662016c0cb005900c691f90eb2512029c116402f806a00bc21c82512b9a20bc4738017064a00940058b7d1aa600c44708647266d00c63b888e10b7e06ca017c251006a573441788e71062237400b83250be2009400d800b005e10d45be8d5300924f6c47085bf0c8e1444381402f802e0094192801b00161e4402482c30139005e017800b04a2009401b95cd002e00fc018800900da20bc47380d1089a10e426780bb015a3ffa018c02504a200c201fc02f002e002c0128ff90012002c226843920d2050c832402f8822005c1288025005e0104036816b089a1cbc01f84f9011901060178017004a013c02080250212005c0a1819e809f005c226802504a2002c01b95cd002e0a24417804f11ce014435e81b91a2e10e499a4051805e005c012929b028610e494b404fa512103498390790872116c0de9308808311349a0402f804a006c045800d065a01b48c2840d22fe002c1be828922a612040f086bd049a0aec39180c2802f09440058025006e573441988850be20034196806d002e00240178041099e0a8a020c00b0e0900be128800b006e5734419880d0be200347fc90411fd604540ce87690a5e1d0200bc411001a0cb4036800b004a00dc01782512b9a20cc406800d147610540848017258900be006832d00da00948c282bf03c2454a012c01b004a043400d802b06fa032a012c44900360094192800b06fa0b8c01780cb0073020c0558038805f0784222802d8f22015a013c00b207e111404940258892009400d802d06fa003419682e302e2139c03840258106006c1718025088a077401340258036078408d401f8106083a00bc16b02710036005800d0106005c00f800d0892005c17180a2802f005c006808300164f4a00bc00d0892005c00680830016007c00b800d00360c7c0df401f937e001200bc00d08920034041800b051e006c161831f0196046a006c01704a200f40068017003e006c128802f004a5874b378050804b002c00b81df023a007c00d80e906421b8c3b8831f1836031441888dd03460944012826904d641f200fc251001626fc02d8553205a185ca3e8b312952002c202806b0ae1005e0028017063e0c841be80410036032c00f4041802e0de4006801b2cde587415f804104fe0c841be831f0e46306c10f88331182002c0f685a7009a4ac4068844d087213dc0378080802f0104006800b050a08ec11b806106461bb42fd80150662013c75c9697002e17043ef406180820cbc030800d00160a1411c806701ce052457a4067801a002c14282371f5206ec0204061801a002c142823900fa0262020c04100090146057802480830034005828f0512006c190823b0c0a0104027c315066208041548de32a190106006800b051e0c8418f801b06fa57b4b0e804101961b34027404180160a3c18f8321001a57b400d8605051208e411d8b310576277402083171b3604aa024cd5316fa1dc4044403b807a004e0058df0801b00340098063004900be1a28066804b002c01e94ef281e019a00fd67d009d004e006837d063e0c841ae8033002618940f3967d003e0794560869d07ba1a8200fc00d064212c4128801b009d004e00581cc801b004c005801f205a002c00289bf001a51f4391401f8026002c0719445003e0c8c012817f007600bc1028049078206040d68fa902ba0ab2024c0130076081400f814b00160a141098d4f06da0d3c18480a08077004c00f8025029e2be2012c00b051e01f4391401f80160a14113828f0c4a004ca2280e30066007c0ed817f0d3a3f540248af1160224543e1940d11e2573a00fc00b051e0cbc00a85fb050a185c0098051003e01cc09682ba803f0d441a7836d07a202e415240138016004c03180050aa612342b8401380160a3c1428617007617ec2e0800b00760a3c14286170dda17ec198801500c2384c12780250026007c10d835b011d0186128800b00760c8c01b821d105e239c14782850c2e1bb42fd83310c8a0054180830d00c2236c0bf80d51faa17c45788aef049619ca030c00b00760c8c14286ed00c100ee005828f050a021c02c80971c2601ec01d807880f7) (ReplayFast.packedGroup 5 0x8003000a50bc000400386fa000a000c001000e002400980010049002600080228007000c0514007800602ba002c0032955000600180cb000a0004041828300750016003800d00061f7c57b8041000a151a003c00301950016113800303b6009c0c983c500a6034c400884b048a2bfa001c009000600f400280068013000c0048033007a017c0fd827704ea50ac0cd8023001e0ddc9c380288013000c01e801f000607ec063818501f601d40234007804a002a002c023000700440028003009a008439240038022000c002c0150109000e0088083000e000c00b81d900560b0c59880f700320df4021803115c20024208800480330a140358404802f00440f581bb0106001c001801904222e2402e8329024a005c02c82af0bf20fe421b844b06b200fc119849709de00b200bc0030652017400c82c31662026421c801d1f5200c40178043285e0192003c0010106005c2088403002605cc0034003802200e400d8085017e09040228613017a0dcc00195a480370044197827f003607640dd808305920de401d802b065a010c0188035006e58740af831c8077012400b4039802200e40ec82c28073004400d8015802a0904001809480371a14008c0110076112400882e3051d0046008801b05c6059c15d8cbf089200e2008c217002200e2000c01f081e1054000801707c6004a024c4110025011e0118012805300a41a64033858a018a014c0290065000600082d880870b140f340418e2600ca01fc28b006500ee000807e8073000405a403787f600ca01ad569006500c6b378032805f0b1409d402d858a0562015c0011f0d009e1628366803f00048ea40178002472a009c0012011003600091c68017000480a400780024732002c1070003005c000801b008e0012000c0170002001c02d8004800f000400b800b005a26fc2a98083000e380c0134001802e00340058001015e076c015801f064a00b40098083004e49d481a92a1251200d41128831105e237447386190d3e238428c929b0932191c1839296804f002c74b841128e5004e192800d00162bcc37186dd023a004c3b8844900722aec31690b6803f009c0008017015e002c6f884490002005c057800b003e01b46f88017037d007e00b803d00163f8400b8001015e00ac016816f1066221400f81ab04e2080a00fc02d002e0004057801e8003005c006800b005a0b0c066803100c609a405b8009000250ac1bb803d002e018c017819a80630b0c2248017007500be9c3809100d10006000805501be0bcc1cc8132804f005c01e401f8056002c222802704e2007a016c0170009009603b8004802f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34324 : (runProg 6 (evenMask 217) (s34324,get4 s34324 0) p34324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [40, 53] [30] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h88 h90 h94 h100 h102 h104 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,Z6745,(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4696,(R Z7259 u82 82),(R u79 Z786 79)⟩,⟨Z1817,Z5247,Z1817,Z1817⟩,⟨(R u113 Z2573 113),Z6091,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3635,Z6873,(R (R Z189 u76 76) u100 100)⟩,⟨Z1006,(R Z4836 u124 124),(R Z7508 u88 88),Z1006⟩,⟨(R u104 Z2076 104),Z5431,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u102 Z2789 102),(R Z6220 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z377 u40 40),Z3847,Z7000,(R Z377 u40 40)⟩,⟨Z1235,(R (R Z4951 u22 22) u76 76),Z7684,Z1235⟩,⟨Z2203,Z5727,Z2203,Z2203⟩,⟨Z2986,(R Z6398 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z647 79),Z4208,Z7131,(R u79 Z647 79)⟩,⟨Z1447,(R Z5081 u22 22),Z1447,Z1447⟩,⟨(R u102 Z2383 102),(R Z5872 u124 124),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3209,Z6580,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3463,Z6769,(R u65 Z26 65)⟩,⟨(R Z887 u22 22),(R Z4740 u76 76),(R Z7290 u82 82),(R Z887 u22 22)⟩,⟨(R Z1893 u38 38),Z5307,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2636 113),(R Z6127 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,Z6899,(R u65 Z237 65)⟩,⟨Z1057,(R Z4887 u124 124),(R Z7530 u88 88),Z1057⟩,⟨Z2115,(R Z5492 u124 124),Z2115,Z2115⟩,⟨(R u63 Z2824 63),Z6256,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R Z7037 u82 82),(R u65 Z434 65)⟩,⟨(R u90 Z1318 90),(R (R Z4989 u76 76) u124 124),(R Z7727 u94 94),(R u90 Z1318 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5749,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3025 63),Z6458,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z690,(R Z4302 u22 22),Z7161,Z690⟩,⟨(R (R Z1521 u22 22) u26 26),Z5123,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5978,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z6620,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z6808,(R u1 Z44 1)⟩,⟨Z960,Z4765,(R Z7349 u94 94),Z960⟩,⟨(R u102 Z1959 102),(R Z5349 u22 22),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6158,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z287,Z3747,Z6928,Z287⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4909 u76 76),(R Z7578 u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2144,(R Z5606 u124 124),Z2144,Z2144⟩,⟨(R Z2880 u40 40),Z6312,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4058 u22 22) u76 76),Z7065,(R Z484 u26 26)⟩,⟨Z1366,(R Z5030 u76 76),Z7763,Z1366⟩,⟨Z2303,Z5829,Z2303,Z2303⟩,⟨(R u44 Z3091 44),(R Z6518 u94 94),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z728 15),Z4484,(R Z7198 u82 82),(R u15 Z728 15)⟩,⟨Z1623,Z5171,Z1623,Z1623⟩,⟨(R u49 Z2524 49),Z6019,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),Z6670,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R Z6838 u94 94),(R u65 Z118 65)⟩,⟨Z978,(R Z4792 u22 22),Z7445,Z978⟩,⟨(R Z1998 u40 40),(R Z5398 u22 22),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2744 113),(R Z6186 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3794,Z6976,(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),(R Z4932 u76 76),Z7650,(R Z1180 u88 88)⟩,⟨Z2170,(R Z5661 u124 124),Z2170,Z2170⟩,⟨(R u49 Z2927 49),(R Z6362 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4120 u76 76),(R Z7107 u94 94),(R u79 Z555 79)⟩,⟨Z1400,(R (R Z5052 u76 76) u124 124),Z7806,Z1400⟩,⟨Z2358,(R Z5850 u124 124),Z2358,Z2358⟩,⟨Z3175,Z6555,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z751 79),Z4628,(R Z7230 u82 82),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5191,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),Z6050,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,Z6713,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3415,(R (R Z6750 u82 82) u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z793 79),(R Z4716 u124 124),(R Z7264 u82 82),(R u79 Z793 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5264,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2597 49),Z6098,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3642,Z6882,(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4852,(R (R Z7512 u88 88) u94 94),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2089,(R Z5452 u124 124),Z2089,Z2089⟩,⟨Z2794,(R Z6226 u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u104 Z392 104),Z3861,Z7008,(R u104 Z392 104)⟩,⟨(R Z1259 u26 26),(R Z4959 u76 76),(R Z7689 u94 94),(R Z1259 u26 26)⟩,⟨(R Z2236 u108 108),Z5733,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2990 u26 26),Z6410,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z658 79),Z4244,Z7136,(R u79 Z658 79)⟩,⟨Z1471,(R (R Z5086 u22 22) u124 124),Z1471,Z1471⟩,⟨(R u102 Z2388 102),Z5943,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3224,Z6590,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,Z6784,(R u65 Z31 65)⟩,⟨Z922,(R Z4746 u76 76),(R Z7308 u88 88),Z922⟩,⟨(R u102 Z1899 102),Z5311,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u36 Z2663 36),Z6132,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z258,Z3697,(R Z6905 u82 82),Z258⟩,⟨Z1064,Z4894,(R Z7543 u88 88),Z1064⟩,⟨Z2131,(R Z5501 u124 124),Z2131,Z2131⟩,⟨(R u127 Z2840 127),Z6278,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3930,(R Z7043 u82 82),(R u65 Z446 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z4999 u76 76),(R Z7731 u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u44 Z2254 44),Z5817,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3056 127),Z6482,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z695,Z4328,Z7169,Z695⟩,⟨(R (R Z1526 u22 22) u26 26),Z5131,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u44 Z2467 44),Z5991,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3252 127),Z6625,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,Z6820,(R u65 Z65 65)⟩,⟨Z965,Z4769,Z7374,Z965⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5359 u22 22),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2707 49),Z6162,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3759,(R (R Z6948 u88 88) u94 94),(R u102 Z291 102)⟩,⟨Z1132,(R Z4915 u76 76),(R Z7633 u94 94),Z1132⟩,⟨(R u44 Z2148 44),Z5628,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2885 u40 40),Z6318,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4076 u76 76),(R Z7071 u94 94),(R u90 Z495 90)⟩,⟨Z1371,(R Z5035 u76 76),Z7767,Z1371⟩,⟨Z2327,Z5834,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R Z6527 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4508 u124 124),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u15 Z735 15)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5177,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2528 113),Z6026,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),Z6692,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,Z6844,(R u65 Z129 65)⟩,⟨Z982,(R Z4798 u22 22),Z7458,Z982⟩,⟨(R u104 Z2009 104),(R Z5402 u22 22),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2755,(R Z6195 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z341 79),Z3814,Z6981,(R u79 Z341 79)⟩,⟨Z1189,(R Z4936 u76 76),Z7657,Z1189⟩,⟨Z2180,Z5686,Z2180,Z2180⟩,⟨(R u113 Z2943 113),(R Z6368 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z579,Z4144,Z7114,Z579⟩,⟨Z1404,(R (R Z5056 u76 76) u124 124),Z7838,Z1404⟩,⟨Z2367,Z5857,Z2367,Z2367⟩,⟨Z3186,Z6560,Z3186,Z3186⟩⟩,⟨⟨Z758,Z4640,(R Z7236 u82 82),Z758⟩,⟨(R Z1737 u38 38),(R Z5197 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),Z6062,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,(R Z6720 u94 94),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3446,(R Z6755 u82 82),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4728,(R Z7270 u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5287,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2621 113),(R Z6104 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3651,Z6889,(R u1 Z201 1)⟩,⟨Z1023,(R Z4857 u124 124),(R (R Z7520 u88 88) u94 94),Z1023⟩,⟨Z2104,Z5461,Z2104,Z2104⟩,⟨(R u102 Z2798 102),(R Z6231 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3873,Z7015,(R u1 Z408 1)⟩,⟨(R u90 Z1265 90),(R (R Z4964 u76 76) u124 124),(R Z7695 u94 94),(R u90 Z1265 90)⟩,⟨Z2241,Z5739,Z2241,Z2241⟩,⟨(R u90 Z3001 90),Z6420,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z671,(R Z4268 u22 22),Z7143,Z671⟩,⟨(R Z1494 u94 94),Z5095,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u102 Z2392 102),Z5959,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R Z3228 u94 94),Z6598,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R Z6794 u88 88),(R u1 Z36 1)⟩,⟨Z939,(R Z4750 u76 76),(R Z7318 u88 88),Z939⟩,⟨Z1923,(R Z5316 u22 22),Z1923,Z1923⟩,⟨(R u36 Z2667 36),Z6137,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3733,(R Z6911 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨Z1072,Z4900,(R Z7556 u88 88),Z1072⟩,⟨Z2136,Z5507,Z2136,Z2136⟩,⟨(R u127 Z2849 127),Z6287,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3976 u76 76),(R Z7049 u82 82),(R u65 Z452 65)⟩,⟨Z1341,(R Z5005 u76 76),Z7739,Z1341⟩,⟨(R u44 Z2258 44),(R Z5821 u124 124),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3063 127),(R Z6495 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z710,Z4424,(R Z7176 u82 82),Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5140,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2503 u108 108),Z5999,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3257 127),Z6659,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3547,Z6827,(R Z87 u82 82)⟩,⟨Z970,Z4781,Z7394,Z970⟩,⟨(R u102 Z1967 102),(R Z5366 u22 22),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2724,(R Z6170 u82 82),Z2724,Z2724⟩⟩,⟨⟨Z300,Z3763,(R Z6955 u88 88),Z300⟩,⟨Z1142,(R Z4920 u76 76),(R Z7639 u94 94),Z1142⟩,⟨(R u44 Z2152 44),(R Z5645 u124 124),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u104 Z2897 104),Z6335,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4098 u76 76),(R (R Z7084 u88 88) u94 94),(R u90 Z505 90)⟩,⟨Z1382,(R (R Z5040 u76 76) u124 124),Z7785,Z1382⟩,⟨Z2345,Z5840,Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z6536,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4528,(R (R Z7209 u82 82) u88 88),(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),Z5183,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2532 113),(R Z6034 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z6698,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z158,Z3614,Z6852,Z158⟩,⟨Z986,Z4806,Z7466,Z986⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5409 u22 22),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6200 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z349,Z3826,(R Z6986 u94 94),Z349⟩,⟨Z1199,(R (R Z4941 u22 22) u76 76),Z7663,Z1199⟩,⟨(R Z2184 u108 108),(R Z5700 u124 124),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2953 113),(R Z6380 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u44 Z585 44),Z4172,(R Z7118 u94 94),(R u44 Z585 44)⟩,⟨Z1414,Z5065,Z7851,Z1414⟩,⟨(R Z2374 u38 38),Z5863,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3195,Z6566,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z762 15),Z4657,(R (R Z7244 u82 82) u94 94),(R u15 Z762 15)⟩,⟨(R u36 Z1770 36),(R Z5207 u22 22),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2548 49),Z6068,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,(R Z6731 u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R Z6763 u82 82),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4735 u22 22) u76 76),(R Z7282 u82 82),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5294,Z1871,Z1871⟩,⟨(R u113 Z2632 113),(R Z6116 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3665,Z6893,(R u65 Z225 65)⟩,⟨(R Z1048 u22 22),Z4878,(R Z7525 u88 88),(R Z1048 u22 22)⟩,⟨Z2109,Z5485,Z2109,Z2109⟩,⟨(R u63 Z2808 63),Z6246,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3878,Z7031,(R u1 Z423 1)⟩,⟨Z1277,(R Z4983 u76 76),(R Z7703 u94 94),Z1277⟩,⟨(R u44 Z2246 44),(R Z5745 u124 124),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u90 Z3011 90),(R Z6450 u94 94),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z683,(R Z4290 u22 22),Z7149,Z683⟩,⟨Z1503,Z5101,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5966,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z6615,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R Z6802 u88 88),(R u1 Z40 1)⟩,⟨Z949,Z4757,Z7339,Z949⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5325 u22 22) u124 124),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6147,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z281,Z3741,(R Z6916 u82 82),Z281⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4904 u76 76),(R Z7564 u88 88),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u44 Z2140 44),Z5600,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2859,Z6302,Z2859,Z2859⟩⟩,⟨⟨(R Z480 u26 26),Z4040,Z7056,(R Z480 u26 26)⟩,⟨Z1351,(R Z5009 u76 76),Z7746,Z1351⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5825,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3084,(R Z6502 u94 94),Z3084,Z3084⟩⟩,⟨⟨(R Z720 u94 94),Z4460,(R Z7184 u82 82),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5146 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2512 49),Z6008,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3263 127),Z6664,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3560,(R Z6831 u94 94),(R u1 Z104 1)⟩,⟨Z974,(R Z4786 u22 22),Z7424,Z974⟩,⟨(R u102 Z1975 102),(R (R Z5371 u22 22) u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2733 113),(R (R Z6179 u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3769,(R Z6971 u94 94),(R u15 Z315 15)⟩,⟨Z1168,(R Z4925 u76 76),Z7644,Z1168⟩,⟨Z2156,Z5655,Z2156,Z2156⟩,⟨(R u49 Z2917 49),Z6346,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4112 u76 76),(R Z7091 u88 88),(R u15 Z519 15)⟩,⟨Z1392,(R Z5047 u76 76),Z7794,Z1392⟩,⟨Z2351,Z5846,Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6546,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4544,(R (R Z7214 u82 82) u88 88),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5187,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z6040,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),Z6706,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z162,Z3618,Z6860,Z162⟩,⟨Z990,(R Z4811 u124 124),(R Z7502 u88 88),Z990⟩,⟨(R u104 Z2066 104),(R Z5414 u22 22),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u102 Z2782 102),(R Z6210 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z365,Z3831,(R Z6991 u94 94),Z365⟩,⟨(R Z1203 u22 22),(R (R Z4947 u22 22) u76 76),Z7676,(R Z1203 u22 22)⟩,⟨(R Z2188 u108 108),Z5706,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2961,(R Z6390 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z634 15),(R Z4184 u124 124),(R Z7124 u94 94),(R u15 Z634 15)⟩,⟨(R u90 Z1422 90),Z5072,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2378,(R Z5868 u124 124),Z2378,Z2378⟩,⟨Z3199,Z6571,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z766 15),Z4681,(R Z7254 u82 82),(R u15 Z766 15)⟩,⟨(R Z1812 u100 100),Z5219,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2568 113),Z6079,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3378,Z6738,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,Z6746,(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z4708,(R Z7261 u82 82),(R u79 Z787 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5256 u124 124),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2575 113),Z6092,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3637,Z6878,(R Z190 u100 100)⟩,⟨Z1016,Z4838,(R Z7509 u88 88),Z1016⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5432,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u102 Z2791 102),(R Z6222 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z378 u40 40),Z3848,Z7005,(R Z378 u40 40)⟩,⟨Z1247,(R Z4953 u76 76),Z7686,Z1247⟩,⟨Z2204,Z5728,Z2204,Z2204⟩,⟨(R Z2987 u26 26),(R Z6399 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z648 79),Z4224,Z7133,(R u79 Z648 79)⟩,⟨Z1452,(R Z5083 u22 22),Z1452,Z1452⟩,⟨(R u102 Z2385 102),Z5879,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3214,Z6586,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3464,Z6775,(R u65 Z27 65)⟩,⟨(R Z888 u26 26),(R Z4743 u76 76),(R Z7291 u82 82),(R Z888 u26 26)⟩,⟨(R Z1894 u38 38),(R Z5308 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2645,(R Z6128 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z239 65),Z3684,Z6900,(R u65 Z239 65)⟩,⟨Z1058,Z4888,(R Z7535 u88 88),Z1058⟩,⟨Z2116,Z5495,Z2116,Z2116⟩,⟨(R u63 Z2826 63),Z6262,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3884,(R (R Z7039 u82 82) u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1324 90),(R Z4990 u76 76),(R Z7728 u94 94),(R u90 Z1324 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z5750 u124 124),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3031 63),Z6463,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z691,(R Z4304 u22 22),Z7162,Z691⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5125 u124 124),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5982,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z6622,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,Z6809,(R u1 Z45 1)⟩,⟨Z961,(R Z4766 u124 124),(R Z7350 u94 94),Z961⟩,⟨(R u102 Z1960 102),(R (R Z5350 u22 22) u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6159,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z288 102),Z3749,Z6929,(R u102 Z288 102)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z4910 u76 76),Z7588,(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2145,Z5607,Z2145,Z2145⟩,⟨(R Z2882 u40 40),Z6314,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4060 u22 22) u76 76),Z7066,(R Z485 u26 26)⟩,⟨Z1367,(R Z5031 u76 76),Z7764,Z1367⟩,⟨Z2318,(R Z5830 u124 124),Z2318,Z2318⟩,⟨Z3093,(R Z6519 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z730 15),Z4496,(R Z7199 u82 82),(R u15 Z730 15)⟩,⟨Z1629,Z5173,Z1629,Z1629⟩,⟨(R u113 Z2525 113),Z6020,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),Z6672,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,Z6839,(R u65 Z126 65)⟩,⟨Z979,(R Z4795 u22 22),Z7450,Z979⟩,⟨(R Z2001 u40 40),(R Z5399 u22 22),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2745 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3808,Z6978,(R u79 Z331 79)⟩,⟨Z1181,(R Z4933 u76 76),Z7651,Z1181⟩,⟨Z2171,Z5662,Z2171,Z2171⟩,⟨(R u49 Z2930 49),(R Z6363 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z556 79),Z4124,Z7108,(R u79 Z556 79)⟩,⟨Z1401,(R Z5053 u76 76),Z7807,Z1401⟩,⟨Z2360,Z5851,Z2360,Z2360⟩,⟨Z3177,Z6556,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z752 79),Z4632,(R Z7232 u82 82),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5192 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z6054,Z2541,Z2541⟩,⟨Z3320,(R Z6714 u82 82),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R Z6752 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z794 79),Z4720,(R Z7266 u82 82),(R u79 Z794 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5265,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2598 49),Z6099,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z194,Z3644,Z6883,Z194⟩,⟨(R Z1020 u82 82),Z4853,(R (R Z7513 u88 88) u94 94),(R Z1020 u82 82)⟩,⟨Z2095,Z5457,Z2095,Z2095⟩,⟨(R u102 Z2795 102),(R Z6227 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u104 Z397 104),Z3863,Z7010,(R u104 Z397 104)⟩,⟨(R Z1260 u26 26),(R Z4960 u76 76),(R Z7691 u94 94),(R Z1260 u26 26)⟩,⟨(R Z2237 u108 108),Z5735,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2991 u26 26),Z6411,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4248 u124 124),Z7137,(R u79 Z659 79)⟩,⟨Z1490,(R Z5087 u22 22),Z1490,Z1490⟩,⟨(R u102 Z2389 102),Z5954,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3225 u94 94),Z6592,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z6785,(R u65 Z32 65)⟩,⟨Z934,(R Z4747 u76 76),(R Z7310 u88 88),Z934⟩,⟨(R u102 Z1905 102),(R Z5312 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u36 Z2664 36),Z6134,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z268 u22 22),Z3701,(R (R Z6906 u82 82) u94 94),(R Z268 u22 22)⟩,⟨Z1069,Z4897,(R Z7544 u88 88),Z1069⟩,⟨Z2133,Z5503,Z2133,Z2133⟩,⟨(R u127 Z2841 127),Z6282,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3962,(R Z7044 u82 82),(R u65 Z447 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5000 u76 76) u124 124),Z7735,(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 Z2255 44),Z5818,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3057 127),Z6484,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z702,Z4354,Z7171,Z702⟩,⟨Z1553,Z5134,Z1553,Z1553⟩,⟨(R Z2478 u40 40),Z5994,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3253 127),Z6627,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z6821,(R u65 Z66 65)⟩,⟨Z966,Z4773,Z7376,Z966⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5361 u22 22) u124 124),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2712 49),Z6163,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3760,(R Z6949 u88 88),(R u102 Z292 102)⟩,⟨Z1135,(R Z4916 u76 76),(R Z7634 u94 94),Z1135⟩,⟨(R u44 Z2149 44),(R Z5630 u124 124),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2886,Z6319,Z2886,Z2886⟩⟩,⟨⟨(R u90 Z502 90),(R Z4080 u76 76),Z7074,(R u90 Z502 90)⟩,⟨Z1375,(R Z5036 u76 76),Z7768,Z1375⟩,⟨Z2342,(R Z5837 u124 124),Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R Z6530 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4512,(R (R Z7205 u82 82) u88 88),(R u15 Z739 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5178,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2529 113),Z6027,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),Z6694,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,Z6845,(R u65 Z130 65)⟩,⟨Z983,Z4801,Z7462,Z983⟩,⟨(R u104 Z2010 104),(R Z5405 u22 22),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2764,(R Z6196 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z343 79),Z3816,(R Z6982 u94 94),(R u79 Z343 79)⟩,⟨Z1190,(R (R Z4937 u22 22) u76 76),Z7658,Z1190⟩,⟨Z2181,Z5689,Z2181,Z2181⟩,⟨(R u113 Z2946 113),(R Z6370 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4148,Z7115,(R u44 Z580 44)⟩,⟨Z1411,(R Z5057 u22 22),Z7839,Z1411⟩,⟨(R Z2369 u38 38),(R Z5858 u124 124),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3189,Z6562,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z759 15),(R Z4644 u124 124),(R Z7237 u82 82),(R u15 Z759 15)⟩,⟨(R u102 Z1755 102),(R Z5204 u22 22),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2545 49),Z6063,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,Z6721,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R Z6760 u82 82),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4732 u124 124),(R Z7271 u82 82),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1834 36),Z5288,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2622 113),Z6106,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3654,(R Z6890 u94 94),(R u1 Z211 1)⟩,⟨(R Z1044 u22 22),Z4858,(R (R Z7521 u88 88) u94 94),(R Z1044 u22 22)⟩,⟨Z2105,(R Z5462 u124 124),Z2105,Z2105⟩,⟨(R u102 Z2799 102),Z6234,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3874,Z7023,(R u1 Z411 1)⟩,⟨(R u90 Z1267 90),(R Z4965 u76 76),(R Z7696 u94 94),(R u90 Z1267 90)⟩,⟨(R u44 Z2243 44),Z5740,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3008,Z6436,Z3008,Z3008⟩⟩,⟨⟨Z677,(R Z4272 u22 22),Z7144,Z677⟩,⟨(R Z1495 u94 94),Z5098,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u102 Z2394 102),Z5960,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3229 u94 94),Z6599,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R (R Z6795 u88 88) u94 94),(R u1 Z37 1)⟩,⟨Z940,Z4751,(R Z7332 u94 94),Z940⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5320 u22 22),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2669,Z6139,Z2669,Z2669⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3735,(R Z6913 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨Z1074,(R Z4901 u124 124),(R Z7561 u88 88),Z1074⟩,⟨(R u44 Z2137 44),(R Z5508 u124 124),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z2850 127),Z6290,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z455,Z3992,(R Z7050 u82 82),Z455⟩,⟨Z1343,(R Z5006 u76 76),Z7740,Z1343⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5822,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R Z3068 u124 124),(R Z6496 u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z715,Z4428,(R (R Z7177 u82 82) u94 94),Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5141,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z6000,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),Z6660,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3553,Z6828,Z88⟩,⟨Z971,(R Z4782 u124 124),Z7396,Z971⟩,⟨(R u102 Z1968 102),(R Z5367 u22 22),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2727 113),(R Z6171 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,(R Z6956 u88 88),(R u15 Z308 15)⟩,⟨Z1153,(R (R Z4921 u22 22) u76 76),(R Z7640 u94 94),Z1153⟩,⟨Z2153,Z5649,Z2153,Z2153⟩,⟨(R u104 Z2902 104),Z6336,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4100 u76 76),(R Z7085 u88 88),(R Z507 u76 76)⟩,⟨Z1388,(R Z5043 u76 76),Z7786,Z1388⟩,⟨Z2347,(R Z5841 u124 124),Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6538,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4532,(R (R Z7211 u82 82) u88 88),(R u79 Z744 79)⟩,⟨Z1659,Z5184,Z1659,Z1659⟩,⟨(R u113 Z2533 113),(R Z6035 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),Z6699,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3615,Z6853,(R u36 Z159 36)⟩,⟨Z987,Z4807,Z7467,Z987⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5411 u22 22),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6202 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z353,Z3827,(R Z6988 u94 94),Z353⟩,⟨Z1200,(R (R Z4944 u22 22) u76 76),Z7665,Z1200⟩,⟨(R Z2185 u108 108),(R Z5703 u124 124),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2955 113),(R Z6386 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z618,Z4173,(R Z7119 u94 94),Z618⟩,⟨(R Z1418 u26 26),Z5066,Z7852,(R Z1418 u26 26)⟩,⟨Z2375,(R Z5864 u124 124),Z2375,Z2375⟩,⟨Z3196,Z6567,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z763 15),Z4661,(R (R Z7245 u82 82) u94 94),(R u15 Z763 15)⟩,⟨Z1783,Z5210,Z1783,Z1783⟩,⟨(R u49 Z2549 49),Z6070,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,(R Z6734 u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R Z6765 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4736 u76 76),(R Z7287 u82 82),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,Z5297,Z1885,Z1885⟩,⟨(R u113 Z2633 113),Z6118,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3666,Z6895,(R u65 Z226 65)⟩,⟨Z1051,Z4884,(R Z7527 u88 88),Z1051⟩,⟨Z2110,(R Z5486 u124 124),Z2110,Z2110⟩,⟨(R u63 Z2814 63),(R Z6250 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3879,Z7032,(R u1 Z424 1)⟩,⟨Z1280,(R Z4986 u76 76),(R Z7704 u94 94),Z1280⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5746,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R Z3012 u124 124),(R Z6451 u94 94),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z686,(R Z4296 u22 22),Z7150,Z686⟩,⟨Z1504,Z5116,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5968,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),Z6616,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R Z6803 u88 88),(R u1 Z41 1)⟩,⟨Z950,Z4761,Z7340,Z950⟩,⟨(R u102 Z1955 102),(R Z5326 u22 22),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2695 u124 124),Z6148,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u102 Z282 102),Z3742,(R Z6918 u88 88),(R u102 Z282 102)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z4905 u22 22) u76 76),(R Z7565 u88 88),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2141,Z5601,Z2141,Z2141⟩,⟨Z2863,(R Z6306 u94 94),Z2863,Z2863⟩⟩,⟨⟨Z481,(R Z4044 u124 124),(R Z7057 u94 94),Z481⟩,⟨Z1355,(R (R Z5010 u76 76) u124 124),Z7747,Z1355⟩,⟨Z2295,(R Z5826 u124 124),Z2295,Z2295⟩,⟨(R u44 Z3085 44),(R Z6503 u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4464 u124 124),(R Z7185 u82 82),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5165,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),Z6015,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z6665,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R Z6835 u94 94),(R u65 Z115 65)⟩,⟨Z975,(R Z4787 u22 22),Z7426,Z975⟩,⟨Z1977,(R Z5372 u22 22),Z1977,Z1977⟩,⟨(R u113 Z2738 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3771,Z6972,(R u15 Z317 15)⟩,⟨(R Z1176 u88 88),(R Z4926 u76 76),Z7646,(R Z1176 u88 88)⟩,⟨Z2167,Z5656,Z2167,Z2167⟩,⟨(R u49 Z2920 49),(R Z6354 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4114 u76 76) u124 124),(R Z7092 u88 88),(R u15 Z531 15)⟩,⟨Z1393,(R (R Z5049 u76 76) u124 124),Z7795,Z1393⟩,⟨Z2352,Z5847,Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6547,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4548 u124 124),(R (R Z7227 u82 82) u94 94),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5188 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6042,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),Z6707,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z173,Z3619,Z6870,Z173⟩,⟨Z995,Z4812,(R Z7503 u88 88),Z995⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5415 u22 22) u124 124),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2783,(R Z6212 u82 82),Z2783,Z2783⟩⟩,⟨⟨Z367,Z3832,Z6992,Z367⟩,⟨(R Z1204 u22 22),(R (R Z4948 u22 22) u76 76),Z7677,(R Z1204 u22 22)⟩,⟨Z2189,(R Z5707 u124 124),Z2189,Z2189⟩,⟨Z2965,(R Z6394 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z643,Z4188,(R Z7125 u94 94),Z643⟩,⟨Z1425,(R Z5073 u22 22),Z1425,Z1425⟩,⟨(R u102 Z2379 102),(R Z5869 u124 124),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3200,Z6572,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z767 15),Z4684,(R Z7255 u82 82),(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),(R Z5220 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2569 113),Z6086,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,Z6739,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3403,Z6747,(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4712,(R Z7262 u82 82),(R u79 Z788 79)⟩,⟨(R u36 Z1821 36),Z5257,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2593 u82 82),Z6094,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3639,Z6880,(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4846,(R Z7510 u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2083,(R Z5441 u124 124),Z2083,Z2083⟩,⟨Z2792,(R Z6223 u82 82),Z2792,Z2792⟩⟩,⟨⟨(R Z379 u40 40),Z3849,Z7006,(R Z379 u40 40)⟩,⟨Z1248,(R Z4955 u76 76),Z7687,Z1248⟩,⟨Z2229,(R Z5730 u124 124),Z2229,Z2229⟩,⟨(R Z2988 u26 26),(R Z6400 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z656 79),Z4232,Z7134,(R u79 Z656 79)⟩,⟨Z1454,(R Z5084 u22 22),Z1454,Z1454⟩,⟨Z2386,Z5891,Z2386,Z2386⟩,⟨Z3215,Z6587,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,Z6776,(R u65 Z28 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4744 u76 76),(R Z7292 u82 82),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1896 u38 38),Z5309,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2647,Z6130,Z2647,Z2647⟩⟩,⟨⟨Z244,Z3686,(R Z6901 u82 82),Z244⟩,⟨Z1059,Z4890,(R Z7536 u88 88),Z1059⟩,⟨Z2121,Z5496,Z2121,Z2121⟩,⟨(R u127 Z2834 127),Z6264,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3885,(R Z7041 u82 82),(R u65 Z440 65)⟩,⟨(R u90 Z1330 90),(R Z4991 u76 76),(R Z7729 u94 94),(R u90 Z1330 90)⟩,⟨(R u44 Z2252 44),Z5751,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3036 63),Z6470,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z693,(R (R Z4306 u22 22) u124 124),Z7167,Z693⟩,⟨(R Z1524 u22 22),Z5127,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5987 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z6623,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R Z6818 u94 94),(R u65 Z62 65)⟩,⟨Z963,Z4767,Z7359,Z963⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5352 u22 22),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2700,Z6160,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z289 102),Z3756,Z6938,(R u102 Z289 102)⟩,⟨Z1129,(R Z4913 u76 76),Z7594,Z1129⟩,⟨Z2146,Z5625,Z2146,Z2146⟩,⟨(R Z2883 u40 40),Z6315,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4062 u76 76),Z7067,(R u90 Z491 90)⟩,⟨Z1369,(R Z5032 u76 76),Z7765,Z1369⟩,⟨Z2319,Z5832,Z2319,Z2319⟩,⟨Z3124,(R Z6522 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z732 15),Z4500,(R (R Z7202 u82 82) u88 88),(R u15 Z732 15)⟩,⟨Z1630,Z5174,Z1630,Z1630⟩,⟨(R u113 Z2526 113),Z6022,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),Z6690,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z6840,(R u65 Z127 65)⟩,⟨Z980,(R Z4796 u22 22),Z7451,Z980⟩,⟨(R Z2002 u40 40),(R Z5400 u22 22),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2750,(R (R Z6191 u82 82) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z334 79),Z3810,Z6979,(R u79 Z334 79)⟩,⟨Z1187,(R Z4934 u76 76),Z7652,Z1187⟩,⟨Z2172,Z5681,Z2172,Z2172⟩,⟨(R u49 Z2932 49),(R Z6364 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4128 u22 22),Z7109,(R u79 Z557 79)⟩,⟨Z1402,(R (R Z5054 u76 76) u124 124),Z7814,Z1402⟩,⟨Z2361,Z5853,Z2361,Z2361⟩,⟨Z3183,Z6558,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z754 79),Z4634,(R Z7234 u82 82),(R u79 Z754 79)⟩,⟨Z1712,(R Z5193 u22 22),Z1712,Z1712⟩,⟨(R u49 Z2542 49),Z6055,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z6717 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R (R Z6753 u82 82) u94 94),(R u1 Z9 1)⟩,⟨(R Z810 u76 76),(R Z4721 u124 124),(R Z7268 u82 82),(R Z810 u76 76)⟩,⟨(R u36 Z1828 36),(R Z5266 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2608 49),(R Z6102 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3647,(R Z6884 u82 82),(R u1 Z199 1)⟩,⟨(R Z1021 u88 88),Z4855,(R (R Z7518 u88 88) u94 94),(R Z1021 u88 88)⟩,⟨Z2096,Z5458,Z2096,Z2096⟩,⟨(R u102 Z2796 102),(R Z6228 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z400 u88 88),Z3866,Z7012,(R Z400 u88 88)⟩,⟨(R u90 Z1262 90),(R Z4962 u76 76),(R Z7693 u94 94),(R u90 Z1262 90)⟩,⟨(R Z2238 u108 108),(R Z5736 u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2997,Z6415,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z660 79),Z4252,Z7141,(R u79 Z660 79)⟩,⟨Z1491,Z5090,Z1491,Z1491⟩,⟨Z2390,Z5955,Z2390,Z2390⟩,⟨(R Z3226 u94 94),Z6594,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z6790,(R u65 Z34 65)⟩,⟨Z935,(R Z4748 u76 76),(R Z7316 u88 88),Z935⟩,⟨(R u102 Z1906 102),(R Z5314 u22 22),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2665,Z6135,Z2665,Z2665⟩⟩,⟨⟨(R Z269 u38 38),Z3703,(R Z6908 u82 82),(R Z269 u38 38)⟩,⟨Z1070,Z4898,(R Z7545 u88 88),Z1070⟩,⟨Z2134,(R Z5504 u124 124),Z2134,Z2134⟩,⟨(R u127 Z2846 127),Z6284,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3973 u76 76),(R Z7045 u82 82),(R u65 Z449 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5001 u76 76),Z7737,(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5819,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3061 127),Z6490,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z704,Z4360,Z7172,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5135,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u104 Z2494 104),Z5996,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3254 127),Z6628,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,Z6825,(R u65 Z68 65)⟩,⟨Z967,Z4777,Z7386,Z967⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5362 u22 22),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2717 49),Z6164,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3761,(R Z6950 u88 88),(R u102 Z293 102)⟩,⟨Z1136,(R Z4917 u76 76),(R Z7635 u94 94),Z1136⟩,⟨(R u44 Z2150 44),Z5631,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u104 Z2888 104),Z6326,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z503,(R Z4092 u76 76),Z7081,Z503⟩,⟨Z1376,(R Z5038 u76 76),Z7775,Z1376⟩,⟨Z2343,Z5838,Z2343,Z2343⟩,⟨(R u63 Z3140 63),Z6534,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4524,(R (R Z7206 u82 82) u88 88),(R u15 Z741 15)⟩,⟨(R Z1655 u94 94),Z5179,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2530 113),Z6030,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z6695,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z139,Z3602,Z6846,Z139⟩,⟨Z984,Z4802,Z7464,Z984⟩,⟨Z2029,(R (R Z5406 u22 22) u124 124),Z2029,Z2029⟩,⟨(R Z2775 u22 22),(R Z6198 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3817,(R Z6983 u94 94),(R u79 Z344 79)⟩,⟨Z1191,(R (R Z4939 u22 22) u76 76),Z7659,Z1191⟩,⟨Z2182,Z5692,Z2182,Z2182⟩,⟨(R u113 Z2947 113),(R Z6372 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u44 Z581 44),Z4160,Z7116,(R u44 Z581 44)⟩,⟨Z1412,Z5061,Z7842,Z1412⟩,⟨(R Z2370 u38 38),Z5859,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3192,Z6563,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z760 15),Z4648,(R (R Z7238 u82 82) u94 94),(R u15 Z760 15)⟩,⟨(R Z1762 u100 100),(R Z5205 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2546 49),Z6066,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,Z6722,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R Z6761 u82 82),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4733 u76 76),(R Z7279 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5290 u124 124),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2623 113),Z6110,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3661,Z6891,(R u1 Z213 1)⟩,⟨(R Z1045 u22 22),Z4876,(R Z7522 u88 88),(R Z1045 u22 22)⟩,⟨Z2107,Z5463,Z2107,Z2107⟩,⟨Z2801,(R Z6238 u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z414 1),Z3875,Z7025,(R u1 Z414 1)⟩,⟨(R u90 Z1268 90),(R Z4979 u76 76),(R Z7701 u94 94),(R u90 Z1268 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z5741 u124 124),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u90 Z3009 90),Z6438,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z679,(R Z4284 u22 22),Z7146,Z679⟩,⟨(R Z1496 u94 94),Z5099,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2397,(R Z5962 u82 82),Z2397,Z2397⟩,⟨(R u63 Z3234 63),Z6607,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R Z6796 u88 88),(R u1 Z38 1)⟩,⟨Z941,Z4753,Z7333,Z941⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5323 u22 22),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2680,Z6140,Z2680,Z2680⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3738,(R Z6914 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1075,Z4902,(R Z7562 u88 88),Z1075⟩,⟨(R u44 Z2138 44),Z5587,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z2852 127),Z6291,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z459,Z4008,(R Z7051 u82 82),Z459⟩,⟨Z1349,(R Z5007 u76 76),Z7744,Z1349⟩,⟨(R u44 (R u36 Z2260 36) 44),Z5823,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3075,(R Z6498 u94 94),Z3075,Z3075⟩⟩,⟨⟨(R Z718 u94 94),Z4440,(R Z7178 u82 82),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5144,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),Z6006,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),Z6662,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,(R Z6829 u94 94),(R u1 Z91 1)⟩,⟨Z972,Z4783,(R Z7403 u88 88),Z972⟩,⟨(R u102 Z1969 102),(R Z5369 u22 22),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2731 113),(R Z6174 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,(R Z6957 u88 88),(R u15 Z309 15)⟩,⟨Z1154,(R Z4922 u76 76),(R Z7642 u94 94),Z1154⟩,⟨Z2154,(R Z5650 u124 124),Z2154,Z2154⟩,⟨(R Z2907 u88 88),Z6338,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z512,(R Z4106 u76 76),(R Z7087 u88 88),Z512⟩,⟨Z1389,(R (R Z5045 u76 76) u124 124),Z7791,Z1389⟩,⟨Z2348,Z5843,Z2348,Z2348⟩,⟨(R u127 Z3154 127),Z6539,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4536,(R (R Z7212 u82 82) u88 88),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5185 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),Z6038,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),Z6702,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3616,Z6854,(R u36 Z160 36)⟩,⟨Z988,Z4809,(R Z7491 u88 88),Z988⟩,⟨(R u104 Z2064 104),(R Z5412 u22 22),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6203 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z354,Z3829,(R Z6989 u94 94),Z354⟩,⟨Z1201,(R (R Z4945 u22 22) u76 76),Z7666,Z1201⟩,⟨(R Z2186 u108 108),Z5704,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2956 113),(R Z6387 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4176,(R Z7120 u94 94),(R u15 Z621 15)⟩,⟨(R Z1420 u26 26),Z5069,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u102 Z2376 102),Z5865,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3197,Z6568,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z764 15),(R Z4668 u124 124),(R Z7248 u82 82),(R u15 Z764 15)⟩,⟨Z1791,Z5211,Z1791,Z1791⟩,⟨(R u49 Z2550 49),Z6071,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,Z6736,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z6767,(R u65 Z24 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4738 u76 76),(R Z7288 u82 82),(R (R Z885 u22 22) u26 26)⟩,⟨Z1886,Z5299,Z1886,Z1886⟩,⟨(R u113 Z2634 113),Z6122,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3668,Z6897,(R u65 Z227 65)⟩,⟨Z1052,Z4885,(R Z7528 u88 88),Z1052⟩,⟨Z2112,Z5490,Z2112,Z2112⟩,⟨(R u63 Z2815 63),Z6254,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3880,Z7033,(R u1 Z426 1)⟩,⟨Z1287,(R Z4987 u76 76),(R Z7708 u94 94),Z1287⟩,⟨(R u44 Z2248 44),Z5747,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3018,Z6454,Z3018,Z3018⟩⟩,⟨⟨Z688,(R Z4298 u22 22),Z7151,Z688⟩,⟨Z1510,Z5119,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5970,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z6618,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R Z6804 u88 88),(R u1 Z42 1)⟩,⟨Z951,Z4763,Z7342,Z951⟩,⟨(R u102 Z1956 102),(R Z5341 u22 22),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2696 u100 100),Z6155,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u102 Z283 102),Z3745,Z6920,(R u102 Z283 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4906 u76 76),(R Z7566 u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2142,Z5603,Z2142,Z2142⟩,⟨Z2872,Z6310,Z2872,Z2872⟩⟩,⟨⟨(R Z482 u26 26),(R Z4052 u76 76),Z7060,(R Z482 u26 26)⟩,⟨Z1362,(R Z5011 u76 76),Z7755,Z1362⟩,⟨Z2300,Z5827,Z2300,Z2300⟩,⟨Z3086,(R Z6510 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R Z722 u94 94),Z4468,(R Z7187 u82 82),(R Z722 u94 94)⟩,⟨Z1606,Z5166,Z1606,Z1606⟩,⟨(R u49 Z2515 49),Z6016,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),Z6666,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R Z6836 u94 94),(R u65 Z116 65)⟩,⟨Z976,(R Z4788 u22 22),(R Z7436 u94 94),Z976⟩,⟨Z1989,(R Z5392 u22 22),Z1989,Z1989⟩,⟨(R u113 Z2739 113),(R Z6182 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3773,Z6973,(R u15 Z318 15)⟩,⟨(R Z1177 u88 88),(R Z4929 u76 76),Z7648,(R Z1177 u88 88)⟩,⟨Z2168,Z5659,Z2168,Z2168⟩,⟨(R u49 Z2921 49),(R (R Z6358 u88 88) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4115 u76 76) u124 124),(R Z7093 u88 88),(R u79 Z550 79)⟩,⟨Z1394,(R Z5050 u76 76),Z7796,Z1394⟩,⟨Z2354,(R Z5848 u124 124),Z2354,Z2354⟩,⟨(R u127 Z3165 127),Z6548,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4551,(R Z7228 u82 82),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5189,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z6043,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3316 u124 124),Z6708,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨Z179,Z3620,Z6871,Z179⟩,⟨Z1004,Z4827,(R Z7504 u88 88),Z1004⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5416 u22 22),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u102 Z2787 102),(R Z6218 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z375 u40 40),Z3842,Z6998,(R Z375 u40 40)⟩,⟨(R Z1205 u22 22),(R (R Z4949 u22 22) u76 76),Z7682,(R Z1205 u22 22)⟩,⟨(R u44 Z2191 44),Z5725,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2971,(R Z6395 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z645 79),(R Z4192 u22 22),(R Z7126 u94 94),(R u79 Z645 79)⟩,⟨(R u90 Z1431 90),(R Z5077 u22 22),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2381,Z5870,Z2381,Z2381⟩,⟨Z3201,Z6578,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z768 15),(R Z4688 u124 124),(R Z7256 u82 82),(R u15 Z768 15)⟩,⟨(R Z1814 u100 100),Z5236,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2570 113),Z6087,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,Z6740,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R Z6748 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z792 79),(R Z4714 u124 124),(R Z7263 u82 82),(R u79 Z792 79)⟩,⟨(R u36 Z1822 36),Z5260,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2594,Z6095,Z2594,Z2594⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3641,Z6881,(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4848,(R Z7511 u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2084,Z5443,Z2084,Z2084⟩,⟨(R u102 Z2793 102),(R Z6224 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u104 Z386 104),Z3854,Z7007,(R u104 Z386 104)⟩,⟨(R Z1256 u26 26),(R Z4958 u76 76),(R Z7688 u94 94),(R Z1256 u26 26)⟩,⟨Z2230,Z5731,Z2230,Z2230⟩,⟨(R Z2989 u26 26),Z6402,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z657 79),Z4240,Z7135,(R u79 Z657 79)⟩,⟨Z1470,(R Z5085 u22 22),Z1470,Z1470⟩,⟨Z2387,Z5915,Z2387,Z2387⟩,⟨Z3220,Z6588,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,Z6783,(R u65 Z30 65)⟩,⟨Z917,(R Z4745 u76 76),Z7299,Z917⟩,⟨Z1897,(R Z5310 u124 124),Z1897,Z1897⟩,⟨(R u36 Z2653 36),Z6131,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z247,Z3688,(R (R Z6903 u82 82) u88 88),Z247⟩,⟨Z1063,Z4891,(R Z7537 u88 88),Z1063⟩,⟨Z2130,(R Z5497 u124 124),Z2130,Z2130⟩,⟨(R u127 Z2837 127),Z6270,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3886,(R (R Z7042 u82 82) u94 94),(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z4998 u76 76),(R Z7730 u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z5752 u124 124),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u63 Z3037 63),Z6479,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z694,(R Z4312 u22 22),Z7168,Z694⟩,⟨(R (R Z1525 u22 22) u26 26),Z5130,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2454,Z5990,Z2454,Z2454⟩,⟨(R u127 Z3251 127),Z6624,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,Z6819,(R u65 Z63 65)⟩,⟨Z964,(R Z4768 u22 22),Z7360,Z964⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5355 u22 22),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2706 49),Z6161,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z290,Z3758,(R Z6947 u88 88),Z290⟩,⟨Z1130,(R Z4914 u76 76),Z7595,Z1130⟩,⟨(R u44 Z2147 44),Z5627,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2884 u40 40),Z6317,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z492,(R Z4072 u76 76),Z7070,Z492⟩,⟨Z1370,(R (R Z5034 u76 76) u124 124),Z7766,Z1370⟩,⟨Z2326,(R Z5833 u124 124),Z2326,Z2326⟩,⟨(R u63 Z3125 63),(R Z6526 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4504,(R (R Z7203 u82 82) u88 88),(R u15 Z734 15)⟩,⟨Z1631,Z5175,Z1631,Z1631⟩,⟨(R u113 Z2527 113),Z6023,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),Z6691,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,Z6842,(R u65 Z128 65)⟩,⟨Z981,(R (R Z4797 u22 22) u124 124),Z7453,Z981⟩,⟨(R u104 Z2004 104),(R (R Z5401 u22 22) u124 124),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2753,(R Z6194 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z340 79),Z3813,Z6980,(R u79 Z340 79)⟩,⟨Z1188,(R (R Z4935 u76 76) u124 124),Z7656,Z1188⟩,⟨Z2179,Z5683,Z2179,Z2179⟩,⟨(R u113 Z2940 113),(R Z6366 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4140,Z7110,(R Z562 u76 76)⟩,⟨Z1403,(R Z5055 u76 76),Z7817,Z1403⟩,⟨Z2364,(R Z5855 u124 124),Z2364,Z2364⟩,⟨Z3185,Z6559,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z757 79),Z4636,(R Z7235 u82 82),(R u79 Z757 79)⟩,⟨(R u36 Z1726 36),(R Z5195 u22 22),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2543 49),(R Z6058 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,Z6719,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R Z6754 u82 82),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4724 u124 124),(R Z7269 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5267,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2610 49),(R Z6103 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3649,(R Z6887 u88 88),(R u1 Z200 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4856,(R (R Z7519 u88 88) u94 94),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2102,Z5460,Z2102,Z2102⟩,⟨Z2797,(R Z6230 u82 82),Z2797,Z2797⟩⟩,⟨⟨Z406,Z3868,Z7014,Z406⟩,⟨(R u90 Z1264 90),(R Z4963 u76 76),(R Z7694 u94 94),(R u90 Z1264 90)⟩,⟨(R Z2240 u108 108),Z5737,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z2998 90),Z6419,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z669,(R Z4264 u22 22),Z7142,Z669⟩,⟨Z1493,Z5091,Z1493,Z1493⟩,⟨(R u102 Z2391 102),Z5958,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R Z3227 u94 94),Z6595,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z3491,(R Z6793 u88 88),Z35⟩,⟨Z938,(R (R Z4749 u76 76) u124 124),(R Z7317 u88 88),Z938⟩,⟨Z1911,(R Z5315 u22 22),Z1911,Z1911⟩,⟨(R u36 Z2666 36),Z6136,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3704,(R Z6909 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1071,(R Z4899 u124 124),(R Z7555 u88 88),Z1071⟩,⟨Z2135,(R Z5506 u124 124),Z2135,Z2135⟩,⟨(R u127 Z2847 127),Z6286,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3975 u76 76),(R Z7047 u82 82),(R u65 Z450 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5004 u76 76),Z7738,(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5820,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3062 127),(R Z6494 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z708,(R Z4362 u124 124),(R (R Z7174 u82 82) u88 88),Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5136 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u104 Z2495 104),Z5998,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3256 127),Z6658,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,Z6826,(R u65 Z70 65)⟩,⟨Z969,Z4780,Z7392,Z969⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5365 u22 22),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2719 49),Z6166,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z294,Z3762,(R Z6953 u88 88),Z294⟩,⟨Z1141,(R (R Z4919 u76 76) u124 124),(R Z7637 u94 94),Z1141⟩,⟨(R u44 Z2151 44),Z5643,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u104 Z2891 104),Z6334,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4096 u76 76),(R Z7083 u88 88),(R u90 Z504 90)⟩,⟨Z1381,(R Z5039 u76 76),Z7783,Z1381⟩,⟨Z2344,Z5839,Z2344,Z2344⟩,⟨(R u127 Z3151 127),Z6535,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4527,(R (R Z7207 u82 82) u88 88),(R u79 Z742 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5181 u124 124),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2531 113),Z6031,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z6696,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z6847,Z141⟩,⟨Z985,Z4805,Z7465,Z985⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5408 u22 22),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6199 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3823,(R Z6984 u94 94),(R u79 Z346 79)⟩,⟨Z1192,(R (R Z4940 u22 22) u76 76),Z7661,Z1192⟩,⟨(R Z2183 u108 108),Z5694,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2952 113),(R Z6378 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u44 Z584 44),Z4168,Z7117,(R u44 Z584 44)⟩,⟨Z1413,Z5062,Z7849,Z1413⟩,⟨(R Z2372 u38 38),(R Z5862 u124 124),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3194,Z6564,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z761 15),Z4652,(R (R Z7239 u82 82) u94 94),(R u15 Z761 15)⟩,⟨Z1765,(R (R Z5206 u22 22) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6067,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3355,Z6728,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R Z6762 u82 82),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4734 u76 76),(R Z7281 u82 82),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u36 Z1841 36) u40 40),Z5291,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R u113 Z2624 113),(R Z6114 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3663,Z6892,(R u65 Z221 65)⟩,⟨(R Z1046 u22 22),Z4877,(R Z7523 u88 88),(R Z1046 u22 22)⟩,⟨Z2108,Z5484,Z2108,Z2108⟩,⟨Z2806,Z6242,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),Z3877,Z7026,(R u1 Z415 1)⟩,⟨(R u90 Z1271 90),(R Z4980 u76 76),(R Z7702 u94 94),(R u90 Z1271 90)⟩,⟨(R u44 Z2245 44),Z5743,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u90 Z3010 90),Z6440,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z680,(R Z4286 u22 22),Z7148,Z680⟩,⟨(R Z1497 u94 94),(R Z5100 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),Z6608,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R Z6797 u88 88),(R u1 Z39 1)⟩,⟨Z948,Z4756,Z7335,Z948⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5324 u22 22),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2686,Z6146,Z2686,Z2686⟩⟩,⟨⟨Z276,Z3739,(R Z6915 u82 82),Z276⟩,⟨Z1112,(R Z4903 u124 124),(R Z7563 u88 88),Z1112⟩,⟨(R u44 Z2139 44),(R Z5596 u124 124),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2855,(R Z6294 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z472,Z4036,(R Z7052 u82 82),Z472⟩,⟨Z1350,(R Z5008 u76 76),Z7745,Z1350⟩,⟨(R u44 Z2261 44),Z5824,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u44 Z3081 44),(R Z6499 u94 94),(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨Z719,Z4456,(R Z7180 u82 82),Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5145,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),Z6007,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),Z6663,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3557,(R Z6830 u94 94),(R u1 Z92 1)⟩,⟨Z973,(R Z4784 u22 22),Z7415,Z973⟩,⟨(R u102 Z1970 102),(R Z5370 u22 22),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2732 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3767,(R Z6958 u88 88),(R u15 Z314 15)⟩,⟨Z1167,(R Z4924 u76 76),Z7643,Z1167⟩,⟨Z2155,(R Z5652 u124 124),Z2155,Z2155⟩,⟨Z2912,Z6342,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z518 15),(R Z4108 u76 76),(R Z7089 u88 88),(R u15 Z518 15)⟩,⟨Z1390,(R Z5046 u76 76),Z7793,Z1390⟩,⟨Z2349,Z5844,Z2349,Z2349⟩,⟨(R u127 Z3162 127),Z6540,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4540,(R (R Z7213 u82 82) u88 88),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5186,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z6039,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),Z6703,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3617,Z6855,(R u36 Z161 36)⟩,⟨Z989,Z4810,(R Z7498 u88 88),Z989⟩,⟨(R u104 Z2065 104),(R (R Z5413 u22 22) u124 124),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2781,(R Z6204 u82 82),Z2781,Z2781⟩⟩,⟨⟨Z356,Z3830,(R Z6990 u94 94),Z356⟩,⟨Z1202,(R (R Z4946 u22 22) u76 76),Z7674,Z1202⟩,⟨Z2187,(R Z5705 u124 124),Z2187,Z2187⟩,⟨(R u113 Z2958 113),(R Z6389 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4180,(R Z7122 u94 94),(R u15 Z622 15)⟩,⟨(R u90 Z1421 90),(R Z5071 u124 124),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2377,Z5867,Z2377,Z2377⟩,⟨Z3198,Z6570,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z765 15),Z4680,(R Z7253 u82 82),(R u15 Z765 15)⟩,⟨Z1808,Z5218,Z1808,Z1808⟩,⟨(R u49 Z2551 49),Z6078,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3376,(R Z6737 u94 94),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R Z6768 u94 94),(R u65 Z25 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4739 u76 76),(R Z7289 u82 82),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1892 u38 38),(R Z5301 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2635 113),(R Z6126 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3670,Z6898,(R u65 Z232 65)⟩,⟨Z1053,Z4886,(R Z7529 u88 88),Z1053⟩,⟨Z2113,Z5491,Z2113,Z2113⟩,⟨(R u63 Z2820 63),Z6255,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z429,Z3881,Z7036,Z429⟩,⟨(R u90 Z1317 90),(R Z4988 u76 76),(R Z7709 u94 94),(R u90 Z1317 90)⟩,⟨(R u44 Z2249 44),(R Z5748 u124 124),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3024 63),Z6455,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z689,(R Z4300 u22 22),Z7159,Z689⟩,⟨Z1516,Z5120,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5974 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),Z6619,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R Z6805 u88 88),(R u1 Z43 1)⟩,⟨Z952,Z4764,(R Z7343 u94 94),Z952⟩,⟨(R u102 Z1957 102),(R Z5348 u22 22),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6156,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z286 102),Z3746,(R Z6921 u94 94),(R u102 Z286 102)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4908 u76 76),(R Z7567 u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2143,Z5605,Z2143,Z2143⟩,⟨Z2874,Z6311,Z2874,Z2874⟩⟩,⟨⟨(R Z483 u26 26),(R Z4056 u76 76),Z7064,(R Z483 u26 26)⟩,⟨Z1364,(R Z5029 u76 76),Z7758,Z1364⟩,⟨Z2301,Z5828,Z2301,Z2301⟩,⟨(R u44 Z3087 44),(R Z6512 u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z723 u94 94),Z4472,(R Z7194 u82 82),(R Z723 u94 94)⟩,⟨Z1617,Z5168,Z1617,Z1617⟩,⟨(R u49 Z2518 49),Z6018,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),Z6667,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R Z6837 u94 94),(R u65 Z117 65)⟩,⟨Z977,(R Z4791 u22 22),Z7444,Z977⟩,⟨Z1990,(R Z5393 u22 22),Z1990,Z1990⟩,⟨(R u113 Z2743 113),(R Z6184 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3774,Z6974,(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R Z4930 u76 76),Z7649,(R Z1179 u88 88)⟩,⟨Z2169,Z5660,Z2169,Z2169⟩,⟨(R u49 Z2926 49),(R Z6361 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4116 u76 76) u124 124),(R Z7094 u88 88),(R u79 Z551 79)⟩,⟨Z1399,(R Z5051 u76 76),Z7804,Z1399⟩,⟨Z2355,Z5849,Z2355,Z2355⟩,⟨(R u127 Z3166 127),Z6554,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4552,(R Z7229 u82 82),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5190 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2539 113),(R Z6046 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3317,Z6711,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3632,Z6872,(R Z188 u76 76)⟩,⟨Z1005,Z4834,(R Z7506 u88 88),Z1005⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5417 u22 22) u124 124),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2788,(R Z6219 u82 82),Z2788,Z2788⟩⟩,⟨⟨(R Z376 u40 40),Z3845,Z6999,(R Z376 u40 40)⟩,⟨(R Z1208 u22 22),(R (R (R Z4950 u22 22) u76 76) u124 124),Z7683,(R Z1208 u22 22)⟩,⟨(R u44 Z2197 44),Z5726,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2977,(R Z6396 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z646 79),Z4204,Z7128,(R u79 Z646 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5080 u22 22),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u102 Z2382 102),(R Z5871 u124 124),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3208,Z6579,Z3208,Z3208⟩⟩,⟨⟨Z784,Z4692,(R Z7257 u82 82),Z784⟩,⟨(R Z1815 u100 100),(R Z5245 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2572 113),Z6090,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,Z6744,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34324 ok34324)
