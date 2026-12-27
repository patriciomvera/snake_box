import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s40488 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 120956211920916) (lf 57349)) (node (lf 15302230148) (lf 7600923328666862616592) (lf 15302230148) (lf 15302230148)) (node (lf 8486466157489704943750) (lf 1080949679992766492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 1135017065582264392) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3309885) (lf 1062950674377441336) (lf 11476770955)) (node (lf 61026049810471) (lf 113261241024556) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 113255335444520) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2105585) (lf 9150666047623862812768) (lf 2105585) (lf 2105585))) (node (node (lf 1204243) (lf 3211625) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 131954281152576) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191345281055680184474) (lf 1135001672419541036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8121131065) (lf 13288333382) (lf 8121131065) (lf 8121131065))) (node (node (lf 51129237020685) (lf 1135001672419401772) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311931) (lf 7379472334386467536924) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 837769591349788726) (lf 1990891) (lf 1990891)) (node (lf 909407) (lf 127552476479496) (lf 909407) (lf 909407)))) (node (node (node (lf 1597587) (lf 3408159) (lf 990883183661121574) (lf 1597587)) (node (lf 31338833174537) (lf 8265069165716397735952) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233316286277107722) (lf 94563100622888) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104127590573) (lf 9298167929425630068808) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 80999653353768227677749252) (lf 3162443) (lf 14093533244) (lf 80999653353768227677749252)) (node (lf 16174817455) (lf 117659421818926) (lf 16174817455) (lf 16174817455)) (node (lf 64327135158293) (lf 7379481350381815316524) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 14966423564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 3178869) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 15033172044) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 7379562416274619760686) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 16376127604) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489084556) (lf 136352529055828) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570745373) (lf 8264952078723155656732) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274535) (lf 8855301948771138011194) (lf 7047274535) (lf 7047274535)) (node (lf 9445859000902036996286) (lf 93467883945996) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 909820588183748650) (lf 9597689991)) (node (lf 102815948431499) (lf 10469605404) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249124504285601153036) (lf 98961147199528) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194343) (lf 1117015860944044108) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3227987) (lf 129755928952906) (lf 3154255887)) (node (lf 92484965266054652776169490) (lf 131953475846196) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1108007568553853078) (lf 9150422824656682041388) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664576181) (lf 12819152934) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 98966046916740) (lf 3473789) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524816023607) (lf 16912449620) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218653) (lf 7896044232040197341236) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732084845) (lf 76974940848136) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564833) (lf 113259361976336) (lf 1564833) (lf 1564833)) (node (lf 11806208975238779568160) (lf 864776895999770652) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129454227497) (lf 8855337980866691924032) (lf 62129454227497) (lf 62129454227497)) (node (lf 17249018097) (lf 111060070252556) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9740205152082650513412) (lf 3309875) (lf 1062947375842558002) (lf 9740205152082650513412)) (node (lf 1351139265865949226) (lf 622632) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 15101190289) (lf 900825483422728232) (lf 15101190289) (lf 15101190289)) (node (lf 1657395039200723048) (lf 1008923970718318676) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10035172900632860393480) (lf 3318163) (lf 8707908158857985982556) (lf 10035172900632860393480)) (node (lf 1089973376620322962) (lf 109963645616186) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1794139) (lf 8855337969871575646252) (lf 1794139) (lf 1794139)) (node (lf 7986667575) (lf 12819300408) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959644179) (lf 622659) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 783712100156768284) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 98961684267060) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719085) (lf 93467615510536) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6510092321) (lf 9297861653864642740240) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768226848834) (lf 85767544733724) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117020816129425608) (lf 1135012667535818816) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3482023) (lf 91269397528596) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 8707854076080038838292) (lf 155659)) (node (lf 30239724216359) (lf 8855301925681393827856) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 8265123215508996046876) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722712109) (lf 8265069196502723313736) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11476885643) (lf 3408193) (lf 115461069619256) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 123156845821996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222074355730) (lf 119852807913512) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896947) (lf 1564767) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422740499) (lf 3244397) (lf 3422740499) (lf 3422740499)) (node (lf 12416622741) (lf 113263120072776) (lf 12416622741) (lf 12416622741)) (node (lf 1810525) (lf 8855446056262632734764) (lf 1810525) (lf 1810525)) (node (lf 136905775554745) (lf 14966931530) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280084) (lf 105558753935395) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 8855211860285916020764) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 900819986133090358) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 8707908112678497615880) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 120957419880486) (lf 1409359877)) (node (lf 1333122668064743462) (lf 1134986279256752144) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 129206509461643) (lf 819750793317302312) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399415980) (lf 963883575726948428) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 95118293049483) (lf 3293515) (lf 16375513148) (lf 95118293049483)) (node (lf 16174653585) (lf 136351119769646) (lf 16174653585) (lf 16174653585)) (node (lf 64327672045589) (lf 810742496564248620) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 1062972117002059788) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801187861) (lf 3342709) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 13825114190) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 9298023799943902789678) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 1062960575552520266) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 1080983770423492698) (lf 270359) (lf 270359)) (node (lf 1564735) (lf 7084387479601361141788) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 9298059835337991585850) (lf 16577798375) (lf 16577798375)) (node (lf 8658067553) (lf 8560090967907697573900) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 115460130095146) (lf 11208351879)) (node (lf 129205167055019) (lf 119857237147676) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339913230) (lf 1135006070465789992) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943791) (lf 1135043453861691468) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 3424597) (lf 129756465823826) (lf 9731956871)) (node (lf 102816619602099) (lf 105565330604086) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120885333) (lf 864785692092792876) (lf 8120885333) (lf 8120885333)) (node (lf 139104664461493) (lf 12819185706) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691175955) (lf 3383707) (lf 3691175955) (lf 3691175955)) (node (lf 66524279119913) (lf 136353804124246) (lf 66524279119913) (lf 66524279119913)) (node (lf 1135030266232520860) (lf 864790089602433076) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366077) (lf 6272559592575707807752) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564827) (lf 123154966773776) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705568800) (lf 9150449837458353291292) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500509225) (lf 981890277923455040) (lf 66527500509225) (lf 66527500509225)) (node (lf 17248952513) (lf 129751768203276) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 900799099506311300) (lf 3359031) (lf 115460666966066) (lf 900799099506311300)) (node (lf 1417387) (lf 14630469672) (lf 1417387) (lf 1417387)) (node (lf 16174882961) (lf 1116998268757737512) (lf 16174882961) (lf 16174882961)) (node (lf 16175194349) (lf 1135026961187029076) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971768328) (lf 3473761) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325255864371) (lf 119859250413626) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357895706) (lf 94563637755948) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130743) (lf 1004413779926663224) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550643867) (lf 14362894422) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 900805692213231644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 1135006070465986612) (lf 942181) (lf 942181)) (node (lf 9445872513900345131228) (lf 8707664918298619166728) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12953329809) (lf 6641602564839673528336) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 1116978477548535836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 8855446067257749012544) (lf 7315742795) (lf 7315742795)) (node (lf 3227913) (lf 97866467393556) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 8707628905994274553894) (lf 1138821)) (node (lf 100617059360903) (lf 900799095949033488) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 9150666010240467468316) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 1080973869248577608) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 3522881) (lf 134152767569976) (lf 1155085)) (node (lf 11745419407) (lf 98967723868206) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 138546787287080) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 1004384090159480844) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 123158724870216) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555816989) (lf 9298239971626505338924) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238713) (lf 14764728412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506572230797) (lf 981894683016511560) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977629) (lf 6862972507520915324956) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906709733) (lf 1116992771199762486) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 6272640659568023879692) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1122437) (lf 3309863) (lf 8707908129171172032550) (lf 1122437)) (node (lf 32438747504683) (lf 10469310492) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053955576127045770) (lf 95662612267048) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211051) (lf 119852807913548) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293049477) (lf 3359055) (lf 1099008059235991612) (lf 95118293049477)) (node (lf 131953073684624) (lf 105565196386356) (lf 131953073684624) (lf 131953073684624)) (node (lf 5839052823) (lf 7084369473998944649260) (lf 5839052823) (lf 5839052823)) (node (lf 112434676557187077582389332) (lf 1004403881905946644) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981059645083369476) (lf 3449251) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 131955220676686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718491165) (lf 9150485876150976970798) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980598971) (lf 1099000919389798492) (lf 16980598971) (lf 16980598971))) (node (node (lf 221199) (lf 94567664025616) (lf 221199) (lf 221199)) (node (lf 516143) (lf 837755298235498524) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 1135009369000935482) (lf 16040911015) (lf 16040911015)) (node (lf 8658034753) (lf 8560117989505461846028) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13356032135) (lf 3408175) (lf 8707908131370195288106) (lf 13356032135)) (node (lf 1053944578930204810) (lf 138548935098396) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16040714439) (lf 100060658843688) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 1135020364117213262) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3342681) (lf 134155183489116) (lf 13892706443)) (node (lf 133603213615283) (lf 12214501430) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510256201) (lf 8855301941074556616748) (lf 6510256201) (lf 6510256201)) (node (lf 1117027414004498612) (lf 1004403883919212594) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159239) (lf 3539327) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184567) (lf 136354072559706) (lf 136902151184567) (lf 136902151184567)) (node (lf 778331) (lf 8043645206227906461748) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419772) (lf 8117233999950018412552) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826967) (lf 702640709391581200) (lf 1826967) (lf 1826967)) (node (lf 581699) (lf 900805693018800156) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 1135012667535753280) (lf 136905372803303) (lf 136905372803303)) (node (lf 3187075) (lf 9002956940865608237068) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109960827576452) (lf 3522871) (lf 134152364916786) (lf 109960827576452)) (node (lf 15906218155) (lf 16912449576) (lf 15906218155) (lf 15906218155)) (node (lf 131955221397648) (lf 109956800512040) (lf 131955221397648) (lf 131955221397648)) (node (lf 16175177961) (lf 1117024657037197396) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 3162467) (lf 9731940489) (lf 9731940489)) (node (lf 33538930286613) (lf 138550948364346) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139083) (lf 1135001672419475500) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781943) (lf 1564732) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 16107044931) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109979) (lf 981870486713860124) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 9298086853637220974644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703836) (lf 9127297032) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 319523) (lf 774698306382430224) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 8043708243428550230044) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846266603) (lf 9298276011418640646208) (lf 16846266603) (lf 16846266603)) (node (lf 3178765) (lf 8117396136133673811988) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 828753594928267302) (lf 1204359)) (node (lf 126456052433063) (lf 1008885487811264528) (lf 126456052433063) (lf 126456052433063)) (node (lf 50033081294923) (lf 810742494416699432) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091627) (lf 8265105225299742343240) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957921293) (lf 3227975) (lf 9003056044246666379320) (lf 24740957921293)) (node (lf 12953444525) (lf 109962840309806) (lf 12953444525) (lf 12953444525)) (node (lf 6241820755) (lf 1135030259721961512) (lf 6241820755) (lf 6241820755)) (node (lf 16577880243) (lf 1004403881369075724) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 3457393) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 13825065036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605901) (lf 9297969756748374245422) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153058410315284664) (lf 15571083368) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572181645) (lf 1080977173353726030) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311901) (lf 810733699934355484) (lf 68723839311901) (lf 68723839311901)) (node (lf 1941733) (lf 864793388137316410) (lf 1941733) (lf 1941733)) (node (lf 2023647) (lf 91268860657676) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3162411) (lf 101166478721066) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 100066027552796) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458688525) (lf 1116988373152940072) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927759) (lf 138546787287116) (lf 7449927759) (lf 7449927759))) (node (node (lf 774704907479523466) (lf 3490127) (lf 134153707094086) (lf 774704907479523466)) (node (lf 1466419) (lf 12080283700) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 7600896322462261133356) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676543674628493180980) (lf 14966489108) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 99516339626117) (lf 3219847) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 14630469716) (lf 35737953558581) (lf 35737953558581)) (node (lf 105181121531399715726917660) (lf 7084387492795500675124) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16846250171) (lf 6272523563778688778248) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 102264245534736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 9297996768450533867548) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 9298167921729048674362) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050873) (lf 1044912086343712780) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 22541129293829) (lf 3522863) (lf 101167015591986) (lf 22541129293829)) (node (lf 59927477723179) (lf 12214255656) (lf 59927477723179) (lf 59927477723179)) (node (lf 15101190345) (lf 927843783054671912) (lf 15101190345) (lf 15101190345)) (node (lf 13577380161132323242088) (lf 8855419053356566134862) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3178845) (lf 8707773038774536716358) (lf 7600842263877932630150)) (node (lf 837769598330101906) (lf 131953610063926) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 12691900407449786155080) (lf 7600959372857044434988) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 8121147479) (lf 11946156082) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 11543273516) (lf 1269787) (lf 1269787)) (node (lf 1116998273120780468) (lf 138553498501216) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827035) (lf 900818887158333492) (lf 1827035) (lf 1827035)) (node (lf 114852675792886373586534460) (lf 8707610875103090622472) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362346525) (lf 7600761199080276983824) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 8855337961075482624028) (lf 1663171) (lf 1663171)) (node (lf 136905372803273) (lf 981890277923520576) (lf 136905372803273) (lf 136905372803273)) (node (lf 3285391) (lf 9003056020057410568204) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2885902347) (lf 3506491) (lf 909828284765143096) (lf 2885902347)) (node (lf 15906218125) (lf 102266124582956) (lf 15906218125) (lf 15906218125)) (node (lf 1728595) (lf 123151745384488) (lf 1728595) (lf 1728595)) (node (lf 1974509) (lf 8855446079352376918102) (lf 1974509) (lf 1974509))) (node (node (lf 1187981) (lf 3309923) (lf 1187981) (lf 1187981)) (node (lf 11363716799950966136882) (lf 12885590080) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 120410684874907) (lf 9150512896649229615148) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147509) (lf 122610311200828) (lf 8121147509) (lf 8121147509))) (node (node (lf 1286173) (lf 810733699330375708) (lf 1286173) (lf 1286173)) (node (lf 1126004372998013082) (lf 1134992876326158364) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876163) (lf 8855446060660679245876) (lf 1876163) (lf 1876163)) (node (lf 1056863) (lf 108860778528776) (lf 1056863) (lf 1056863))) (node (node (lf 15369412781) (lf 7084360451406527102992) (lf 15369412781) (lf 15369412781)) (node (lf 8486466157489772093634) (lf 9298086840443081441308) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943787) (lf 981894675969966152) (lf 16040943787) (lf 16040943787)) (node (lf 3326221) (lf 1098959680723976212) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3490065) (lf 127553281785876) (lf 155653)) (node (lf 15302295684) (lf 864770298930003984) (lf 15302295684) (lf 15302295684)) (node (lf 1646665) (lf 1116978477548601372) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 927851480038883400) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3326269) (lf 1098979471933276216) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 11543412780) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102157552558725185994768402) (lf 1008919572671741992) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 9298240000213807661152) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 3309929) (lf 1543675923) (lf 1543675923)) (node (lf 12148170901) (lf 136352327729216) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029675162) (lf 8265105209906579554348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121032761) (lf 14966898758) (lf 8121032761) (lf 8121032761))) (node (node (lf 51131384569877) (lf 837765192699297838) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504365) (lf 774704902915325980) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925315) (lf 7379562420672666271798) (lf 1925315) (lf 1925315)) (node (lf 115457138689183988937637950) (lf 129751499767816) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 873778601320824964) (lf 3473695) (lf 1062940778772791334) (lf 873778601320824964)) (node (lf 57728185999399) (lf 1008885487811330064) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233317385788735498) (lf 1080958476085461032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 9298239987019668127816) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 81000834017453136196747268) (lf 3195211) (lf 14764703804) (lf 81000834017453136196747268)) (node (lf 16174669969) (lf 119858445107246) (lf 16174669969) (lf 16174669969)) (node (lf 7852499029) (lf 6862999537914772619308) (lf 7852499029) (lf 7852499029)) (node (lf 2007157) (lf 909804096918732812) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 3195253) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 16107044940) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 864786791067549742) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 16375513183) (lf 8389615707) (lf 8389615707))) (node (node (lf 990878240020267148) (lf 138551552344148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 95509714830349899919687724) (lf 8855247889082935050268) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6912794663) (lf 9150449853951027707962) (lf 6912794663) (lf 6912794663)) (node (lf 2105473) (lf 8560054939110678544396) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 1098971775351881770) (lf 10134560903)) (node (lf 129205167038635) (lf 113260167282716) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495254456089550860) (lf 98961684070440) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 16175194319) (lf 1135030259721961548) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3277139) (lf 134153975529546) (lf 5301739535)) (node (lf 92487031319406406334308386) (lf 136351522422836) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798001593970114710) (lf 7379562415175108132908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 11140849702) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 810733704834072708) (lf 3506557) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136297) (lf 119861129461846) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553499295962) (lf 8264979113515059462196) (lf 138553499295962) (lf 138553499295962)) (node (lf 68727732084797) (lf 8117197971152999383048) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1826977) (lf 9664364560) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705601592) (lf 8043645193033766928412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642313) (lf 9150485886046581620800) (lf 66528037642313) (lf 66528037642313)) (node (lf 17249018081) (lf 115458116829196) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9740205152083120300038) (lf 3326259) (lf 1098976173398392882) (lf 9740205152083120300038)) (node (lf 1351139264859291660) (lf 13825065000) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 16174932113) (lf 105558217064488) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200706664) (lf 1135024762163740756) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224988445433233416) (lf 3375457) (lf 9003074078436385194076) (lf 1224988445433233416)) (node (lf 1482805) (lf 12482871354) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 9150485875051465343020) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130803) (lf 12348809272) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107389979) (lf 1597516) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 810733698323644444) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248821469) (lf 981883680853688372) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719069) (lf 8560054936911655288840) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805813393) (lf 79169937801232) (lf 10805813393) (lf 10805813393)) (node (lf 98530627489893313900199942) (lf 981870486714155036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465800) (lf 8855419045659984740416) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3383707) (lf 93468420816916) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 3195157) (lf 6789167522324991524902) (lf 286739)) (node (lf 30239321546759) (lf 9298023783451228373008) (lf 30239321546759) (lf 30239321546759)) (node (lf 7047028745) (lf 8855446047466539712540) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930637) (lf 9150512912042392404040) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624369291) (lf 3440961) (lf 120958627840056) (lf 13624369291)) (node (lf 11745452199) (lf 131952938975276) (lf 11745452199) (lf 11745452199)) (node (lf 120410953375891) (lf 123151745450024) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332403) (lf 12818907144) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422773267) (lf 3260781) (lf 3422773267) (lf 3422773267)) (node (lf 16443187381) (lf 13422461000) (lf 16443187381) (lf 16443187381)) (node (lf 53332555817045) (lf 9150593961442522431532) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775456441) (lf 14094426194) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280076) (lf 105558753960000) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 9150359765465805717532) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 9150485880549023481910) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 9003056017858387312648) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 129753513033766) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 8265105194513416765456) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129207314768011) (lf 837765192095219752) (lf 129207314768011) (lf 129207314768011)) (node (lf 1135037413930598572) (lf 981897974504865868) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86321394720901) (lf 3342667) (lf 1044956066809086012) (lf 86321394720901)) (node (lf 16174817425) (lf 138550143057966) (lf 16174817425) (lf 16174817425)) (node (lf 12544308438262509879316) (lf 8264952087519248678956) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727597867061) (lf 1099000914021089292) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182836931262867980292) (lf 3252619) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968320663) (lf 117661569302606) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718556749) (lf 900815588086579246) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980599027) (lf 1099000918181838922) (lf 16980599027) (lf 16980599027))) (node (node (lf 270351) (lf 1135026965952036954) (lf 270351) (lf 270351)) (node (lf 532543) (lf 7379535384781250838556) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 102260219150394) (lf 15638257863) (lf 15638257863)) (node (lf 8658067521) (lf 828739301277106188) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355835527) (lf 3506477) (lf 127554758180906) (lf 13355835527)) (node (lf 837765199746654346) (lf 123155772080156) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893198023) (lf 837769590141796392) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 981897974504915022) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 3178841) (lf 134154512400466) (lf 11745239183)) (node (lf 100617462112403) (lf 109963377180726) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510272585) (lf 7896071249239915102252) (lf 6510272585) (lf 6510272585)) (node (lf 1135043461982863588) (lf 11409285162) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 3441023) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 138552827412566) (lf 66524816023593) (lf 66524816023593)) (node (lf 138553297944732) (lf 7600923348458071916596) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727329235005) (lf 6567707497755597504520) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826971) (lf 131951059927056) (lf 1826971) (lf 1826971)) (node (lf 12953526433) (lf 9298023790048298139676) (lf 12953526433) (lf 12953526433)) (node (lf 108807751488355205487820872) (lf 1008911876090331200) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 17248821441) (lf 134149814779916) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 900799099506311300) (lf 3424567) (lf 120958225186866) (lf 900799099506311300)) (node (lf 11611234445) (lf 15033172008) (lf 11611234445) (lf 11611234445)) (node (lf 16175079569) (lf 1135012667535654952) (lf 16175079569) (lf 16175079569)) (node (lf 16175194345) (lf 1080987063388209236) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956877) (lf 3490145) (lf 9731956877) (lf 9731956877)) (node (lf 33538661834773) (lf 123157785346106) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439179) (lf 1008900880974053420) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880279) (lf 1004418177973239864) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 14631329882) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 85767007567900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 927840484922605620) (lf 942183) (lf 942183)) (node (lf 1153060609606975724) (lf 828737102253850632) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15100813457) (lf 7084324422609508073488) (lf 15100813457) (lf 15100813457)) (node (lf 118211393167559) (lf 1134992876326453276) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 9298167925027583557696) (lf 7315742763) (lf 7315742763)) (node (lf 3260681) (lf 8560090972305744085012) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 801731997163995174) (lf 1204357)) (node (lf 127005875364007) (lf 7896107262643771342864) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012041) (lf 9298239962830412316700) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623630630956) (lf 1117002666804412488) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 15944059559947) (lf 3547567) (lf 8707854095871248138296) (lf 15944059559947)) (node (lf 16040452263) (lf 100067235512366) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 1008926169741606952) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 765688908842614796) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 3375473) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 131954818023496) (lf 1499191) (lf 1499191)) (node (lf 51133398294605) (lf 9298276000423524368428) (lf 51133398294605) (lf 51133398294605)) (node (lf 141303956185273) (lf 14967079004) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521223348365) (lf 13086916684) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311925) (lf 6862999529118679597084) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 8265105215404137693238) (lf 16443580645) (lf 16443580645)) (node (lf 2056415) (lf 6567788564747913576460) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000375941) (lf 3375401) (lf 9003056034351061729318) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 94568469331996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173196812426) (lf 927837185984806952) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211047) (lf 123151745450060) (lf 7584211047) (lf 7584211047))) (node (node (lf 6346382602072256233604) (lf 3408207) (lf 111063962566726) (lf 6346382602072256233604)) (node (lf 1080969475363537040) (lf 109963242962996) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 135804116164807) (lf 7084387488397454164012) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582389300) (lf 122605479100436) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83418980840616371454885892) (lf 3473785) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 136353267253326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105181121531399715726983244) (lf 8265069182209072152622) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16846315739) (lf 1099008066416705644) (lf 16846315739) (lf 16846315739))) (node (node (lf 188431) (lf 95667175669776) (lf 188431) (lf 188431)) (node (lf 1581247) (lf 8264979100320919928860) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 8265105217603160948794) (lf 16577781959) (lf 16577781959)) (node (lf 8657969249) (lf 8707691942095406694412) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7305658333200028598407) (lf 3440943) (lf 9003056036550084984874) (lf 7305658333200028598407)) (node (lf 1053944579064422538) (lf 11543085096) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 13893165199) (lf 100061195714600) (lf 13893165199) (lf 13893165199)) (node (lf 1974385) (lf 8043744299713359953998) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3359067) (lf 129757942218856) (lf 11745222791)) (node (lf 102816619585683) (lf 117659958689846) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967253) (lf 9150449846254446313516) (lf 8120967253) (lf 8120967253)) (node (lf 1135041812513980596) (lf 122607492366386) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429642887) (lf 13087408144) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184565) (lf 138553095848026) (lf 136902151184565) (lf 136902151184565)) (node (lf 778327) (lf 8265006135112823734324) (lf 778327) (lf 778327)) (node (lf 114852675792889672658288700) (lf 747672308961034248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627507527822) (lf 6641530507245635469328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 7896107269240841109532) (lf 614467) (lf 614467)) (node (lf 136904835915977) (lf 927847081992372288) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195139) (lf 8560280119092047478796) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1138699) (lf 3359035) (lf 8707908135768241799218) (lf 1138699)) (node (lf 130303739125901) (lf 95669054717996) (lf 130303739125901) (lf 130303739125901)) (node (lf 131956429406352) (lf 981894675969933352) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175177961) (lf 1135039055815114836) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 3195235) (lf 9731940489) (lf 9731940489)) (node (lf 64325524332597) (lf 109964048269376) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733373595) (lf 927836086876094508) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577650871) (lf 778300) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 16107724912) (lf 14698111115) (lf 14698111115)) (node (lf 855786745484361882) (lf 1008892084880736284) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892581) (lf 981883680853753908) (lf 1892581) (lf 1892581)) (node (lf 1153060609204256988) (lf 990866690986704904) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 352291) (lf 9150359758868735950864) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 8265069172313467502620) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 927851479636213832) (lf 15906726091) (lf 15906726091)) (node (lf 3195149) (lf 9002839851673342902292) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 101166210285606) (lf 1597575)) (node (lf 126455515504774) (lf 1116971880478769168) (lf 126455515504774) (lf 126455515504774)) (node (lf 99740291233317385855918146) (lf 819749693805658152) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104127639725) (lf 8265123239698251857992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42333143965709) (lf 3260743) (lf 9003074058645175894072) (lf 42333143965709)) (node (lf 11745468561) (lf 11677564974) (lf 11745468561) (lf 11745468561)) (node (lf 7852433491) (lf 1135039055815114792) (lf 7852433491) (lf 7852433491)) (node (lf 16846315731) (lf 122604942229516) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 688204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398229021) (lf 6863008546213539004462) (lf 51133398229021) (lf 51133398229021)) (node (lf 1121531563521933496) (lf 15839256684) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 720662262378037388) (lf 1135020368882270286) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 33538661785629) (lf 810733700471226396) (lf 33538661785629) (lf 33538661785629)) (node (lf 2007269) (lf 7600923351756606799930) (lf 2007269) (lf 2007269)) (node (lf 2023615) (lf 8560036924712169029644) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 8560118005998136262698) (lf 2617319431)) (node (lf 102816082665643) (lf 102265050841116) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551710733) (lf 1135002771930857512) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449927727) (lf 1008923970718318668) (lf 7449927727) (lf 7449927727))) (node (node (lf 774704907278172292) (lf 3539279) (lf 115462277578826) (lf 774704907278172292)) (node (lf 32439284441139) (lf 117659824472116) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951430) (lf 837764094328520748) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 112434676557187076642734132) (lf 1004423673115541524) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 810733704834072708) (lf 3375485) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772813353) (lf 15033172052) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218715) (lf 7379535397975390371892) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 6567671468958578475016) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 105562780467216) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 7379562406379015110684) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 9298276008120105762874) (lf 1908841) (lf 1908841)) (node (lf 17249050865) (lf 1062926485121630220) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 40134926016521) (lf 3162419) (lf 9002839868166017318962) (lf 40134926016521)) (node (lf 59926403964941) (lf 12482723880) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174932169) (lf 981886979388424232) (lf 16174932169) (lf 16174932169)) (node (lf 13577380161132323242088) (lf 9298140911126400680014) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 3244381) (lf 8707809069770579001418) (lf 1187857)) (node (lf 1089973376620331187) (lf 136351656640566) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1549291054145634376) (lf 900814489111822380) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 8121147447) (lf 14966734898) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378259) (lf 13087719478) (lf 1946378259) (lf 1946378259)) (node (lf 136351858475188) (lf 136355548954736) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827031) (lf 8855337974269622157364) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 9002758780282980319240) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6509830173) (lf 702640712344371216) (lf 6509830173) (lf 6509830173)) (node (lf 1728707) (lf 9150485866255372320796) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063176) (lf 1008911876090396736) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293443) (lf 9003074034455920082956) (lf 3293443) (lf 3293443)))) (node (node (node (lf 5033517067) (lf 3522875) (lf 945857082320977976) (lf 5033517067)) (node (lf 15906218125) (lf 105564659515436) (lf 15906218125) (lf 15906218125)) (node (lf 50033618231379) (lf 131948912148520) (lf 50033618231379) (lf 50033618231379)) (node (lf 17248952553) (lf 9298167937122211463254) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715081) (lf 3342691) (lf 10805715081) (lf 10805715081)) (node (lf 11363716799950966136852) (lf 117660629778496) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 138003407855771) (lf 1008900880974118956) (lf 138003407855771) (lf 138003407855771)) (node (lf 8121147497) (lf 129757338239036) (lf 8121147497) (lf 8121147497))) (node (node (lf 18143888187405) (lf 900805692213190684) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026805) (lf 6641602571436743295004) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925351) (lf 9298167918430513791028) (lf 1925351) (lf 1925351)) (node (lf 1007735) (lf 111059801817096) (lf 1007735) (lf 1007735))) (node (node (lf 15369347205) (lf 810727102864588816) (lf 15369347205) (lf 15369347205)) (node (lf 7896134315035445444742) (lf 963856087936303132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250187) (lf 1008916274136842312) (lf 16846250187) (lf 16846250187)) (node (lf 3375377) (lf 108861583835156) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 548869) (lf 3522833) (lf 129752305074196) (lf 548869)) (node (lf 125356406571140) (lf 7896071233846752313360) (lf 125356406571140) (lf 125356406571140)) (node (lf 7047028807) (lf 1134992876326518812) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930667) (lf 7896134315027861192776) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3350935) (lf 108863999754296) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 117659287601196) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438002440724053245970) (lf 1117005965339246632) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 9298276029010826690656) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 3178861) (lf 3422724115) (lf 3422724115)) (node (lf 16443154611) (lf 138551351017536) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029609626) (lf 8265123224305089069100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950943288) (lf 13557555274) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569869) (lf 1135006070465789987) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 7600833263271384809500) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 864791189114060854) (lf 1990851) (lf 1990851)) (node (lf 2105595) (lf 134149546344456) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3490079) (lf 1098969576328626214) (lf 1089541)) (node (lf 57727112241161) (lf 1080943082922999824) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 1116987273641295912) (lf 129207314800843) (lf 129207314800843)) (node (lf 9298240007368016167084) (lf 9298276015816687157320) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86321394720907) (lf 3244363) (lf 15570108476) (lf 86321394720907)) (node (lf 12953428113) (lf 123156980039726) (lf 12953428113) (lf 12953428113)) (node (lf 6241820693) (lf 7084360466799689891884) (lf 6241820693) (lf 6241820693)) (node (lf 68727597867123) (lf 1004423672578670604) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 3277173) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 16643981388) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057741) (lf 7600923345159537033262) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615675) (lf 16376389748) (lf 8389615675) (lf 8389615675))) (node (node (lf 990879889489035404) (lf 1080981571400237142) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 95509714816837451367415836) (lf 9297969746852769595420) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 108203214782563847118569510) (lf 9298023806540972556346) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 8658067577) (lf 9002776796880513089548) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 108863060230186) (lf 11208302727)) (node (lf 129204227498123) (lf 10469670940) (lf 129204227498123) (lf 129204227498123)) (node (lf 1695823) (lf 1008905279020367912) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1117024657037197388) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3293523) (lf 120960372670546) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 138550545711156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510272597) (lf 864785691555921964) (lf 6510272597) (lf 6510272597)) (node (lf 139104933028021) (lf 14966636582) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 98966516703364) (lf 3539325) (lf 98966516703364) (lf 98966516703364)) (node (lf 35737953542185) (lf 123159664394326) (lf 35737953542185) (lf 35737953542185)) (node (lf 123160135155868) (lf 9297996781644673400884) (lf 123160135155868) (lf 123160135155868)) (node (lf 70926889558077) (lf 8559919828922833928200) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1269911) (lf 117657408552976) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 8265006121918684200988) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 9298059838636526469184) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249018049) (lf 120955675049996) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9740205152083120300036) (lf 3375413) (lf 108863597101106) (lf 9740205152083120300036)) (node (lf 11068532865973856059404) (lf 688168) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16175079625) (lf 105558753935400) (lf 16175079625) (lf 16175079625)) (node (lf 132507192107241) (lf 1008926169741606996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224996691971784716) (lf 3408225) (lf 9003074085033454960744) (lf 1224996691971784716)) (node (lf 33538930286643) (lf 12482936890) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961290) (lf 9298059827641410191404) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130791) (lf 14966784056) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361555) (lf 13826023502) (lf 10537361555) (lf 10537361555)) (node (lf 67624059232307) (lf 837755296490520604) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101304993) (lf 1008905279020564532) (lf 15101304993) (lf 15101304993)) (node (lf 141304224653533) (lf 8707628889501600137224) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12953329821) (lf 1008885487810969616) (lf 12953329821) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 1008892084881031196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621449416) (lf 9150566950839874437184) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3178761) (lf 6789203541226405904404) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 765703200144965670) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 900799095412162576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 9150593952646429409308) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930605) (lf 981894675970031688) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3473729) (lf 127555697705016) (lf 13624500363)) (node (lf 11745452175) (lf 136350985551916) (lf 11745452175) (lf 11745452175)) (node (lf 133605092909203) (lf 131948912214056) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 9127583752) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 3309933) (lf 5570453523) (lf 5570453523)) (node (lf 134702591025301) (lf 117661166649416) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332555817037) (lf 9298167914032467279916) (lf 53332555817037) (lf 53332555817037)) (node (lf 141303956283625) (lf 14093639762) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86322065875085) (lf 109964249628744) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 9297933718055750565916) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 1116992771199696950) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 6789068428839538032652) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 134151559610406) (lf 9463472261)) (node (lf 1333122668064743432) (lf 8265123208911926280208) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1053962173398212802) (lf 864786790262095912) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399366828) (lf 1008919572671742028) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 95117487743109) (lf 3391821) (lf 1062977062656868412) (lf 95117487743109)) (node (lf 105564794618000) (lf 100067638165556) (lf 105564794618000) (lf 105564794618000)) (node (lf 1761367) (lf 8855247897879028072492) (lf 1761367) (lf 1761367)) (node (lf 66528305913909) (lf 1004396185324437524) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981046450943836164) (lf 3408249) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 119860592590926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995575837) (lf 7600959373956556062766) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980599019) (lf 1099000918718709842) (lf 16980599019) (lf 16980599019))) (node (node (lf 778273) (lf 85771570872336) (lf 778273) (lf 778273)) (node (lf 516155) (lf 837755297698627612) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 1135009369000869946) (lf 15638257831) (lf 15638257831)) (node (lf 8658034801) (lf 101164465455116) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208417415) (lf 3522861) (lf 129753781469226) (lf 11208417415)) (node (lf 1053944579064430763) (lf 131951865233436) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040714443) (lf 864791188308672552) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 1008919572671791182) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 3277145) (lf 127558113624156) (lf 13892722831)) (node (lf 133602945179827) (lf 12214435894) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120967255) (lf 8043645201829859950636) (lf 8120967255) (lf 8120967255)) (node (lf 9298276040563618513076) (lf 14966669354) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159251) (lf 3473791) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719541) (lf 123159932829786) (lf 106115288719541) (lf 106115288719541)) (node (lf 138553499295900) (lf 864790090139303988) (lf 138553499295900) (lf 138553499295900)) (node (lf 68726792364093) (lf 666607515668217864) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237135) (lf 136349106503696) (lf 1237135) (lf 1237135)) (node (lf 17248559289) (lf 900805692481929244) (lf 17248559289) (lf 17248559289)) (node (lf 108807456308923179341512744) (lf 1080969471202000960) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9482761497348356702400) (lf 9002902897670079692812) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 109960357789828) (lf 3473719) (lf 127555295051826) (lf 109960357789828)) (node (lf 15906218155) (lf 16107044904) (lf 15906218155) (lf 15906218155)) (node (lf 131956429406408) (lf 109956263641128) (lf 131956429406408) (lf 131956429406408)) (node (lf 16175194345) (lf 1117015860944044116) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956873) (lf 3514795) (lf 9731956873) (lf 9731956873)) (node (lf 64325524299827) (lf 131953878499386) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139091) (lf 1080958476085723180) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880247) (lf 1004423675531460664) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 15033983072) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 927827290380107804) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 8265069185507607035956) (lf 942187) (lf 942187)) (node (lf 1153060609606975708) (lf 101164197019656) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15101075617) (lf 7379472327789397770256) (lf 15101075617) (lf 15101075617)) (node (lf 113812943986823) (lf 927827290783072284) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 9150666030031676768320) (lf 7181262891) (lf 7181262891)) (node (lf 3293449) (lf 828743699323617300) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 97867675353126) (lf 1597573)) (node (lf 127005875298439) (lf 8043681215233716191248) (lf 127005875298439) (lf 127005875298439)) (node (lf 127556839325832) (lf 9298275991627431346204) (lf 127556839325832) (lf 127556839325832)) (node (lf 110016382146554406048989228) (lf 1135017065582329928) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42332338626571) (lf 3162439) (lf 9003002001051137835064) (lf 42332338626571)) (node (lf 16040452239) (lf 102266258800686) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970752647314) (lf 1117012562409111592) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 1004396184787566604) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 3408241) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 136352864600136) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 7084360467899201519662) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315284712) (lf 15570821224) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506840682645) (lf 136347495530563) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221912093) (lf 7084360458003596869660) (lf 35738221912093) (lf 35738221912093)) (node (lf 1908965) (lf 9298276005921082507318) (lf 1908965) (lf 1908965)) (node (lf 2056383) (lf 6789149493632830849036) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1155205) (lf 3424553) (lf 97867943788586) (lf 1155205)) (node (lf 90068884532267570048622626) (lf 95667980976156) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634058124478159274122) (lf 95663149137960) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 131948912214092) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 3440975) (lf 127556637229126) (lf 702640716170477700)) (node (lf 131954281660560) (lf 12080218164) (lf 131954281660560) (lf 131954281660560)) (node (lf 118211661586583) (lf 7379535393577343860780) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187077582258228) (lf 12819005460) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10182981059645553156100) (lf 3539321) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076653868811560468630) (lf 138552290541646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105180088500219139439820828) (lf 1008901980485746734) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16846315707) (lf 5460866824533992112136) (lf 16846315707) (lf 16846315707))) (node (node (lf 778263) (lf 98965710602256) (lf 778263) (lf 778263)) (node (lf 1564859) (lf 8855274910680699322396) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 9150566947541339553850) (lf 16577781927) (lf 16577781927)) (node (lf 8657969217) (lf 9002839847275296391180) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1122313) (lf 3457327) (lf 9003074050948594499626) (lf 1122313)) (node (lf 1417261) (lf 11677319208) (lf 1417261) (lf 1417261)) (node (lf 16040714383) (lf 864793387331960872) (lf 16040714383) (lf 16040714383)) (node (lf 62129856946281) (lf 8265105228598277226574) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 3391835) (lf 134155988795496) (lf 13892706439)) (node (lf 133602945163411) (lf 119858981978166) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120868937) (lf 9298023798844391161900) (lf 8120868937) (lf 8120868937)) (node (lf 1135043461982748852) (lf 11945893938) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429905047) (lf 13087506460) (lf 14429905047) (lf 14429905047)) (node (lf 105565532897460) (lf 131956428636256) (lf 105565532897460) (lf 105565532897460)) (node (lf 778319) (lf 9298023803242437673012) (lf 778319) (lf 778319)) (node (lf 114852675792889672121417788) (lf 91268592222216) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 7084252365015470014480) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 8043681221830785957916) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 9150512907644345892928) (lf 136905372803301) (lf 136905372803301)) (node (lf 3219847) (lf 8707854071681992327180) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2885787659) (lf 3391803) (lf 12348522552) (lf 2885787659)) (node (lf 1417357) (lf 98967589650476) (lf 1417357) (lf 1417357)) (node (lf 1080987069697294480) (lf 1117002666804314152) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 17248952557) (lf 1135043453861691476) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805715085) (lf 3228003) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864341) (lf 12885524544) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139035) (lf 8043708252224643252268) (lf 138003542139035) (lf 138003542139035)) (node (lf 9150697582724241866934) (lf 1826876) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698373275) (lf 16644595832) (lf 14698373275) (lf 14698373275)) (node (lf 1126004372998078634) (lf 1080949679992406044) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925349) (lf 1008905279020630068) (lf 1925349) (lf 1925349)) (node (lf 1056891) (lf 1044909887320457224) (lf 1056891) (lf 1056891))) (node (node (lf 417827) (lf 6641611572038928285712) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 8855364982673246896156) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726059) (lf 109956800544840) (lf 15906726059) (lf 15906726059)) (node (lf 3244301) (lf 9932603412) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 11140562982) (lf 1204363)) (node (lf 126456052375686) (lf 927820693713305616) (lf 126456052375686) (lf 126456052375686)) (node (lf 99739700883462732043010058) (lf 864785690750451752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104396091621) (lf 8855419050058031251528) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42334217707533) (lf 3293511) (lf 13288128572) (lf 42334217707533)) (node (lf 16174669997) (lf 113261375242286) (lf 16174669997) (lf 16174669997)) (node (lf 5704933397) (lf 1135043453861691432) (lf 5704933397) (lf 5704933397)) (node (lf 16846315699) (lf 12818939916) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 3506545) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 14362001484) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 7084387489496965791790) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315186360) (lf 15838576735) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117288054694580748428) (lf 119859854393428) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570810925) (lf 7896017197248293535772) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 864793388674187322) (lf 1892455) (lf 1892455)) (node (lf 1958111) (lf 8707610877302113878028) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764803079) (lf 3244331) (lf 8707691958588081111082) (lf 4764803079)) (node (lf 96218878664843) (lf 105563585773596) (lf 96218878664843) (lf 96218878664843)) (node (lf 59929625468941) (lf 819754091852234792) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 1008926169741606988) (lf 7449731119) (lf 7449731119))) (node (node (lf 774704907479523460) (lf 3162451) (lf 120959835799626) (lf 774704907479523460)) (node (lf 30240126951443) (lf 119858847760436) (lf 30240126951443) (lf 30240126951443)) (node (lf 999917328870719638) (lf 8264979109117012951084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028083) (lf 1062972117538930708) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85771907383428) (lf 3391869) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136309) (lf 16107044948) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890977949) (lf 837768491838160948) (lf 123709890977949) (lf 123709890977949)) (node (lf 9298289549712696230074) (lf 6789032397843495747592) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319063) (lf 109960827043856) (lf 1319063) (lf 1319063)) (node (lf 35738222010401) (lf 864776895462899740) (lf 35738222010401) (lf 35738222010401)) (node (lf 66528037642343) (lf 900825483691229248) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249050849) (lf 1098955282677465100) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740205138888510980100) (lf 3227955) (lf 11945869362) (lf 9740205138888510980100)) (node (lf 59927477723149) (lf 12885426216) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893181585) (lf 1116994970222805032) (lf 13893181585) (lf 13893181585)) (node (lf 1657386792662171752) (lf 9150593980134220103758) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 18143082815497) (lf 3277149) (lf 9003074068540780544074) (lf 18143082815497)) (node (lf 1089971177462849682) (lf 138550679928886) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1549304248956272724) (lf 8043681230626878980140) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 7986896951) (lf 1004423675128807474) (lf 7986896951) (lf 7986896951))) (node (node (lf 3959660571) (lf 13423370312) (lf 3959660571) (lf 3959660571)) (node (lf 136352328261814) (lf 138554572243056) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827023) (lf 9298059832039456702516) (lf 1827023) (lf 1827023)) (node (lf 139105067245789) (lf 6789167505832317108232) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346513) (lf 8264843985735028801552) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 9298059818845317169180) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 1080969471202066496) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3318163) (lf 6567788569145960087572) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597722763) (lf 3178813) (lf 990893079265771576) (lf 9597722763)) (node (lf 1433647) (lf 109962706092076) (lf 1433647) (lf 1433647)) (node (lf 63227757748243) (lf 136347495530536) (lf 63227757748243) (lf 63227757748243)) (node (lf 17248952553) (lf 8855446081551400173658) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187977) (lf 3457383) (lf 1187977) (lf 1187977)) (node (lf 12416622771) (lf 119859653066816) (lf 12416622771) (lf 12416622771)) (node (lf 138003407790235) (lf 1080958476085788716) (lf 138003407790235) (lf 138003407790235)) (node (lf 8121131113) (lf 134155384815676) (lf 8121131113) (lf 8121131113))) (node (node (lf 33537319477269) (lf 900805692213452828) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026797) (lf 6862963500321660567580) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 9298239976024551850036) (lf 1990887) (lf 1990887)) (node (lf 1007727) (lf 115457848393736) (lf 1007727) (lf 1007727))) (node (node (lf 12081004676) (lf 810727103401459728) (lf 12081004676) (lf 12081004676)) (node (lf 8486430125394151096454) (lf 981870486714220572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 1080973869248512072) (lf 16846250155) (lf 16846250155)) (node (lf 3408145) (lf 111060607123476) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155655) (lf 3424531) (lf 134150351650836) (lf 155655)) (node (lf 1368103) (lf 8043645186436697161744) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 8265105201110486532124) (lf 4899528713) (lf 4899528713)) (node (lf 62129722712141) (lf 8043708267617806041160) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624270987) (lf 3375425) (lf 111063023042616) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 119858310889516) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 1135020364117164072) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 9298276037806919712880) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 3195245) (lf 5570207763) (lf 5570207763)) (node (lf 134702322573461) (lf 13422395464) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956382669815962) (lf 9298140892434703007788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554793) (lf 13556768842) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127537679366701088780) (lf 1135006070465912884) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860085) (lf 8264916049926136627228) (lf 68723570860085) (lf 68723570860085)) (node (lf 1089999768121016514) (lf 864791189650931766) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105591) (lf 8560280116893024223240) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3522847) (lf 115459861659686) (lf 872488965)) (node (lf 57728185999369) (lf 1116971880478834704) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410416439435) (lf 1135001672419213352) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080994218402152620) (lf 113255335444556) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95117487743115) (lf 3260747) (lf 15838576700) (lf 95117487743115)) (node (lf 16174817453) (lf 131953073193006) (lf 16174817453) (lf 16174817453)) (node (lf 7852433429) (lf 810742496027377708) (lf 7852433429) (lf 7852433429)) (node (lf 68727329415221) (lf 1044912086343999500) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465171) (lf 3309941) (lf 29139004465171) (lf 29139004465171)) (node (lf 100617327796375) (lf 16912449612) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555702301) (lf 9150449847353957941294) (lf 53332555702301) (lf 53332555702301)) (node (lf 8255332411) (lf 1044946171204460618) (lf 8255332411) (lf 8255332411))) (node (node (lf 270363) (lf 1008926169741606947) (lf 270363) (lf 270363)) (node (lf 95509714830349899516968988) (lf 6863008536317934354460) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040927463) (lf 900822185693216826) (lf 16040927463) (lf 16040927463)) (node (lf 8658067569) (lf 97865930522636) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 111062083518506) (lf 13355786375)) (node (lf 102816082649227) (lf 117658213859356) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339945998) (lf 1080962874132037672) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943823) (lf 1135039055815114828) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 3342675) (lf 127557442535506) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 102266795671606) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5839167561) (lf 7600923344060025405484) (lf 5839167561) (lf 5839167561)) (node (lf 136905641205941) (lf 1004423674323501094) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 131955757547606) (lf 66524816023605) (lf 66524816023605)) (node (lf 1135030266232520860) (lf 7379562419573154644020) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366109) (lf 8707493781512778776584) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269903) (lf 119856431841296) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601568) (lf 8855301932278463594524) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129453998121) (lf 105558754033728) (lf 62129453998121) (lf 62129453998121)) (node (lf 17248952545) (lf 127552744914956) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 79174032212100) (lf 3424565) (lf 111062620389426) (lf 79174032212100)) (node (lf 1351139265865949196) (lf 14362001448) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 15101141137) (lf 1080969471201902632) (lf 15101141137) (lf 15101141137)) (node (lf 16175194349) (lf 1117012562409111636) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784712) (lf 3440993) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339638579221) (lf 117660227125306) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 927836086473424940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 909828286174543928) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361547) (lf 1597524) (lf 10537361547) (lf 10537361547)) (node (lf 33539064422427) (lf 864776894657396764) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214564941984) (lf 1080962874132234292) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104664527069) (lf 97865662087176) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15100813469) (lf 1116971880478474256) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821732469624815622) (lf 1080949679992700956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 9298140903429819285568) (lf 1925227) (lf 1925227)) (node (lf 3211529) (lf 801722101559345172) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 8560054953404329705510) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 7600959357463881646096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512009) (lf 9298167905236374257692) (lf 13490512009) (lf 13490512009)) (node (lf 62129722466349) (lf 1008916274136907848) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 129754720993336) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 138550008840236) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 136347495596072) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 14966390792) (lf 16577896691) (lf 16577896691))) (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16443154581) (lf 119860189937736) (lf 16443154581) (lf 16443154581)) (node (lf 68725987057755) (lf 9150666019036560490540) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283577) (lf 14966997074) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572230805) (lf 927851487487967304) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977645) (lf 6641611578635998052380) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852630117) (lf 1008906378532257846) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 81373255860236) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000343173) (lf 3260711) (lf 8560280133385698639910) (lf 10000343173)) (node (lf 1400875) (lf 9150593946049359642640) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 900815587817930792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 1117005965339246668) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 3490125) (lf 1099005860212703292) (lf 95118293082253)) (node (lf 131954281660588) (lf 102266661453876) (lf 131954281660588) (lf 131954281660588)) (node (lf 5839151175) (lf 9297969755648862617644) (lf 5839151175) (lf 5839151175)) (node (lf 68727329169461) (lf 1004400583371014164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645553156114) (lf 3424633) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9076653869361651925158) (lf 123159127523406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 900815588623450158) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 1062972122370768988) (lf 16980599003) (lf 16980599003))) (node (node (lf 221207) (lf 9664004112) (lf 221207) (lf 221207)) (node (lf 516151) (lf 7600896313666168111132) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 1116994970223018042) (lf 16040911047) (lf 16040911047)) (node (lf 8658034785) (lf 8117396131735627300876) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 134151828045866) (lf 13355901063)) (node (lf 1053937981860438154) (lf 136349911810076) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13893197967) (lf 900819985864507432) (lf 13893197967) (lf 13893197967)) (node (lf 16040714415) (lf 1080977167783460942) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3293529) (lf 129757136912476) (lf 11745222795)) (node (lf 102816485367955) (lf 113261912113206) (lf 102816485367955) (lf 102816485367955)) (node (lf 8120885321) (lf 8265006130714777223212) (lf 8120885321) (lf 8120885321)) (node (lf 1135043461982863540) (lf 1004423674591936554) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14429642899) (lf 3506559) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297269) (lf 131956025983066) (lf 136901614297269) (lf 136901614297269)) (node (lf 794719) (lf 7896071253637961613364) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419804) (lf 81372987424776) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564823) (lf 138548129792016) (lf 1564823) (lf 1564823)) (node (lf 1153027620231119008) (lf 7600959364060951412764) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108807751456828358694338600) (lf 1116998268757835840) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162371) (lf 7748542315054057996300) (lf 3162371) (lf 3162371)))) (node (node (node (lf 109960827576454) (lf 3506487) (lf 129754318340146) (lf 109960827576454)) (node (lf 11611234445) (lf 16643981352) (lf 11611234445) (lf 11611234445)) (node (lf 123159128375440) (lf 927851479636181032) (lf 123159128375440) (lf 123159128375440)) (node (lf 1974511) (lf 1135030259721961556) (lf 1974511) (lf 1974511))) (node (node (lf 1187983) (lf 3539297) (lf 1187983) (lf 1187983)) (node (lf 64324987412501) (lf 136351925076026) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 1116987273641558060) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 1099000916973879352) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 16107044899) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 85767544438812) (lf 138001260109995) (lf 138001260109995)) (node (lf 942115) (lf 8855364995867386429492) (lf 942115) (lf 942115)) (node (lf 1153060609606910172) (lf 8560117987306438590472) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1008911880453062800) (lf 774698305845559312) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127008023060679) (lf 7896134290838605381660) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 9298239982621621616704) (lf 16040960235) (lf 16040960235)) (node (lf 3326217) (lf 101165002326036) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 8707664934791293583398) (lf 1138823)) (node (lf 100067236438150) (lf 79170474967056) (lf 100067236438150) (lf 100067236438150)) (node (lf 1663051) (lf 783720896249823272) (lf 1663051) (lf 1663051)) (node (lf 110016824868412175078228012) (lf 8043744296414825070664) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42332338626565) (lf 3211591) (lf 8707908139066776682552) (lf 42332338626565)) (node (lf 8781505959233624260750) (lf 105564793733166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 1135026961187029032) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 1004400582834143244) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 3441009) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 138551887888456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398294557) (lf 810743595539005486) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445854497302812360888) (lf 15570108511) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682637) (lf 113262784577614) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311917) (lf 7379508363183486566428) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 7379562422871689527354) (lf 16443613413) (lf 16443613413)) (node (lf 2023663) (lf 747674507984289804) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1220741) (lf 3522857) (lf 828755793951522858) (lf 1220741)) (node (lf 90068884478223274941366282) (lf 98966515908636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625469003) (lf 1008901980485435432) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 136347495596108) (lf 7584210991) (lf 7584210991))) (node (node (lf 774698310208405636) (lf 3457359) (lf 129755660517446) (lf 774698310208405636)) (node (lf 131954281644176) (lf 113261777895476) (lf 131954281644176) (lf 131954281644176)) (node (lf 135804116164759) (lf 837764093791649836) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434528969722038816768052) (lf 9932890132) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 14362001492) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726983196) (lf 819754093865517108) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846250203) (lf 6124949611188743929864) (lf 16846250203) (lf 16846250203))) (node (node (lf 778255) (lf 100065222246416) (lf 778255) (lf 778255)) (node (lf 1564855) (lf 9150422815860589019164) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 9298140900131284402234) (lf 15503777959) (lf 15503777959)) (node (lf 8657838145) (lf 9395732492) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 22541129293831) (lf 3506479) (lf 828760191998033970) (lf 22541129293831)) (node (lf 33538124898317) (lf 12080021544) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 102259682132008) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186217) (lf 8265123242996786741326) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 3490139) (lf 134156257230956) (lf 13892968591)) (node (lf 133603213598867) (lf 123157516910646) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120967241) (lf 900814488574951468) (lf 8120967241) (lf 8120967241)) (node (lf 2023543) (lf 12819251250) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 11543085091) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116998273120780468) (lf 136354475212896) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843423) (lf 900818886621462580) (lf 1843423) (lf 1843423)) (node (lf 114852565098911132447113276) (lf 8117315064743311228936) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214830097) (lf 7379400270195359711248) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 8265042150715703230492) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 9298086860234290741312) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260675) (lf 8707908114877520871436) (lf 3260675) (lf 3260675)))) (node (node (node (lf 5033271307) (lf 3440955) (lf 891813885987225656) (lf 5033271307)) (node (lf 1941677) (lf 100067101294636) (lf 1941677) (lf 1941677)) (node (lf 131956429357200) (lf 5637767208) (lf 131956429357200) (lf 131956429357200)) (node (lf 17248952557) (lf 8265123247394833252438) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805715085) (lf 3260771) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299797) (lf 113262583201856) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855819) (lf 8265069181109560524844) (lf 138003407855819) (lf 138003407855819)) (node (lf 2039929) (lf 111057050353724) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 16913031292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 1116978477548240924) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990885) (lf 1135006070466052148) (lf 1990885) (lf 1990885)) (node (lf 1056879) (lf 1062924286098374664) (lf 1056879) (lf 1056879))) (node (node (lf 12148121733) (lf 6862999522521609830416) (lf 12148121733) (lf 12148121733)) (node (lf 127008023044231) (lf 9150512887853136592924) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 963880277192048712) (lf 16040943819) (lf 16040943819)) (node (lf 3293453) (lf 1062930883168141332) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597579) (lf 3359007) (lf 891803990382575654) (lf 1597579)) (node (lf 1035927981531652230) (lf 7896134284241535614992) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 900814488306286632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091565) (lf 9150566955237920948296) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217805837) (lf 3342663) (lf 13556596796) (lf 42334217805837)) (node (lf 12953444497) (lf 11677630510) (lf 12953444497) (lf 12953444497)) (node (lf 64327672045651) (lf 7084333445201925619756) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 9396019212) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 3539313) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 14630469708) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555767885) (lf 837765193303277614) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153058410180968632) (lf 15839518828) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 990879889489084564) (lf 131954482479188) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570810909) (lf 8043591149838238384156) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274567) (lf 8265006138411358617658) (lf 7047274567) (lf 7047274567)) (node (lf 1958079) (lf 6789167508031340363788) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4765048839) (lf 3260715) (lf 11408998442) (lf 4765048839)) (node (lf 129204361732267) (lf 109961632350236) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495245658989871116) (lf 900818886352863272) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16175194347) (lf 1080987063388209228) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973575) (lf 3195219) (lf 127556905664586) (lf 1140973575)) (node (lf 63225878437907) (lf 123157382692916) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951382) (lf 8855274919476792344620) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641320629) (lf 1099000914557960212) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 98966516703378) (lf 3416479) (lf 98966516703378) (lf 98966516703378)) (node (lf 35737953558569) (lf 16643981396) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766813) (lf 837768492375031860) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 630578718649188360) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 9664299024) (lf 1319055) (lf 1319055)) (node (lf 70922862567481) (lf 7600923335263932383260) (lf 70922862567481) (lf 70922862567481)) (node (lf 62129454243881) (lf 900825484228100160) (lf 62129454243881) (lf 62129454243881)) (node (lf 17249050817) (lf 108861046964236) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 79791760605864921497911300) (lf 3277107) (lf 1044932977064640562) (lf 79791760605864921497911300)) (node (lf 1351112876580225036) (lf 13422362664) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 16175079631) (lf 1135009369000722472) (lf 16175079631) (lf 16175079631)) (node (lf 1657395039200723052) (lf 9298167932724164952142) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10035172900632860393480) (lf 3293533) (lf 8707854110164899299410) (lf 10035172900632860393480)) (node (lf 1089973376486105234) (lf 105565599039546) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1549304248956272712) (lf 8265042159511796252716) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 7986798647) (lf 122607895019576) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107144219) (lf 622627) (lf 6107144219) (lf 6107144219)) (node (lf 136352328261812) (lf 138555109113976) (lf 136352328261812) (lf 136352328261812)) (node (lf 1843297) (lf 927840484519936052) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 765686707470549000) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6509830161) (lf 9150287701274697891856) (lf 6509830161) (lf 6509830161)) (node (lf 47834058006599) (lf 927827290380402716) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461640) (lf 1116998268757901376) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326211) (lf 747678906030800916) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10403029131) (lf 3277117) (lf 1044936275599523896) (lf 10403029131)) (node (lf 25841409253391) (lf 11543347244) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026183699) (lf 138546787221544) (lf 63228026183699) (lf 63228026183699)) (node (lf 1974505) (lf 9298276025712291807322) (lf 1974505) (lf 1974505))) (node (node (lf 1319057) (lf 3178857) (lf 1319057) (lf 1319057)) (node (lf 101716973740181) (lf 123158187999296) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675210) (lf 1116987273641623596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528306077753) (lf 13289119814) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537050976269) (lf 109955995164712) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026781) (lf 7084324429206577840156) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 7084387493895012302902) (lf 1892547) (lf 1892547)) (node (lf 974959) (lf 120955406614536) (lf 974959) (lf 974959))) (node (node (lf 15302295724) (lf 9297969740255699828752) (lf 15302295724) (lf 15302295724)) (node (lf 8486466154191170060422) (lf 1008892084881096732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772246187) (lf 1117002666804346952) (lf 15772246187) (lf 15772246187)) (node (lf 3440913) (lf 115458653700116) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p40488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124e34f8492998333045e48bb706fa2e2a923c1670152066a922c7bb0c3e1daa921c55b0dde0fbc26044938242124a920cb0315de0df45465227882a112c2004cc1a44e334c1bf8cc0a47f00d413d8200a47b15fc00d821c86ef0ed41bb523b8062011403352398bd601d42b8823711f6210e4428842a46f2b6c537833f160548d608b8494a46700bc09e92318032019a123c2e10046091c0b88378a45f011410e522d8ab2156c247522b8b6a16c43d0522984760dd2162c1f50589489e1c483951b4536be6018daf06fe377a912c3db022e124a911c73106ed48862f581f304b245ba8bac7bb22e90f3e3df83cea43f0f6c249521d95960cfc579521b8b32080430d8586a433167c01e92178b9e4856030921392061fb647087ec80db00bc036513b8b5a0862427d13b109d4846060828886f30ed41bc520f876a1cc41bc520d82d20682905c5ff011a0942904c7a50d561d4a119c1f300ea08ca903c64d0c92161a902c1f300ea08e2901c41508a21002506ca0d179a026466b5201949e273404c8a8c9f833f147e08fc8a247096c03a843b22453f0621b8fc0a3ff113421a5107a20e2b0c5568341156147f601b813aa3f71e3c3c2871ca3f31e9c3a9512387a617b489191f2a3ef10e486751f5876a1a4434a8374a3e707cc03d8238a3e3166c366481191c220428f7c67d0cda1e828f6c03503f947ae01a82049027221440951e98af615f439e510b8b6e442a8f3c129031147963ca87910f1e084c19a81cd052d20f61d987cb03da0f3a40fc7bf0edd20060ef87b30a9e18dc1d880c106c2238c47489491236207c4278947100224648f1828901ca039c32f8661045e168401d8075004e17ac2c58239108220f4470892b0fb623d4416800d0ae2083c0a486dd03721e0c0ac872106f1478e31b83b101820a1a8f0c7a70e46182c28c87550cbe477e49e893f12290f1e3d483ab03c20e5c1e351dd8c6e183432f51db8f560f128ecc54f0f6615823b9c0af01521dcc0248022a3af0c3c8e1423583e61a1c1b182c310ba08d28eac2751f6d474e2c787490c2d474642d8808a39f467c3dc87a0a39b0f5c2ae855b08011c2e38587130f41472e2538130a39301ec11b51c78d0e129c08286b922660b1a42dc93710b533ae675860d0c1e390a675cceb0c1634328e2c309238700dc10151c18b0e1af431151bf8242125a18cc3af063146f62628b1aa2fb0eac8be51bb87ae012c06b8400a3730144149821aa36f0c7488551b5898a2d0216ac023221e0b5419851b38b2a46c6137917ea35f020c21751ad82d6059c21751ab8ab618b4011816503a546a64a4884ea34f23948d2c93f102d45ee36d917aa34719848d0d13b1161467e396872b0b0d02f62fb8650817302e400880bca33b17ec21687330b0d466e1d983cea333164c38885dca32f06c407251958e5e14fc3b7519382be13a28c8c6370cc1463e31b8209051146360418432a31714fc3b851898f721e8439585fb0b0d461e2c885f30c4d46162a781e122fa158444788eb91da23aa8c1c595230309d48bfc035040145f60f083c8a2f70ebc1048637051206cc18d51798e52058c1b45177876a1ce48bac63f0f4145ce2ac83b50e761e820d2c69f02420b720d1c1a3037606928b7c57122de185a49cc5a3007e0f9a3f3c9390fcd1c7e39887a08e371c7c3c3871aa2e31d1c21e8616a2df241449b88f0a2db1d1c25486b8a2cb00b48b2516b806245a607e8066a2cf03cc033516581e602da484c92b1211458e3a486b8a2c303f4238515f8de60554198515d802e0044035515b8942041c09951598de6055425f515787aa1a140838486901f244440748a1914224dc3f851558e0e1c343d041458b2a07fa09fc145002604fa038c081016501be038800f00dd452e1ec914aa2a716b48a8c323229f013410e514da28a04ea8a5c5ff011a10c2890c2752241452639c8374a28f0204145824ea28b044c08881d2a267216c49b89209053173c8998828a287166410050eb8aba193c22b4773831a064c05481d3022243aa3b8c7710f0a1dca875c0b5004606340c990eaa1ff0c1c87f514191fe173a89fc831113b238444e513d8f0619844a3913b9292244a89cc937114122562cd82028fa31f4444a5137822a050289ac895226724dc47f4839926e20e2898c8971145230e2f585e9208d1f663ec88c29203167c1f247d58faa2402897c117027944b600e813c90bf1f6442f48978faa225a895c30903f944a6452892b1181449e2ca8200a24b10342ef5123883e1f763ee8840a24309dc7e4511f8f4e1982415c939105544762ca859921a522a633f85de8fbb1f74454511b926e20a242ec85d223324ac41e51178b42173a88ac0e9222723a4888c91b100118b60a78153004518a631685750c51443e0a8814d0045443606080e6a217014410e47e387560f1a3f0c6370f66154406081df0ac2238c47487e30fc2234c400891909d2039421d865ea2130bfc36ac11505b9037e04c80de8d9f1b542bb86cea20f441c884833d159144265819107868e0ce456d510589a613145a4510387063672880c499211143fe08a90fd8d2a0b7287dc1bd038a068287cd08b0872421a87bc16702d610ca87ad0870876423a879c1bf038e0682878c78d0f0a05a41bb50ef8f1a1e2c876c04921d701340e950e98066050a873c1e10789) (q (ReplayFast.packedGroup 6 0x4b5647288e91222246496852d38f6a1f8a968c7550efa197a967c803111d4b363db87e2a59700c410151a7a522469c0c552998f6e4a62964c0c3088d4b1e2c985e0a58b246433052c382ba062a960c08301754afe0c591a70ac14af6448891ea577027c3078266a57300c492b52b783620daa95ad25300d54ace2e392b18c6a1982957c561255b23ac48e52ab81fa01ba954c5c723214a9e31e8288a54b22c42244837906e247a951c0e724521982950d11110314a7e39184e6a53b1d5448888e4a5374a4488980e6a5331f8c94bc88f252b23ac2b0529390862092944c03724af165410152538082010c0e952518fb6208a925c5910bb9465e8cb818aa22b44549485239837223e291bc0e50cbe48a6402891ea44f00b40599219802e019a908c3eb098147fe06180e6a3ef00c40fe51dd9232197a43dc87b11dd476e090869f05bd472e0078019028547263a9858f0ea920061da88008ee700cc3b9518987b246228e3c1d724a547061ec9226a33b07cc91c519387b247fa16ac3b705a946162cb91c08fc314343f0517b881248628bac1f5238d08d61768234a2e30d0c8bd516da4de492a886c0292395439e3d391dc92a3163c8b6494f8b1e45c24a6c3ab2309037e0eb80de92970ed494449498aa2495a4a3c3b924a124fe21d91f6927b1cb48ba493787624842498c3b9245124ae7a69236924b0eac8ed491b8bda4722480c551232523b61e8890091c30f648ce42c183ea0b021e4c3ab07910a1e1d88286847307cc11c423783e608da211c3d30845235e0ee910c8ac3153c2b043e187a20f821f3c3d107cd0c6e1d7831a841f07c4107420d83e20832144c3b105110a0e1d88282883f0f4c20f4317875e0c5a142c3b105090b1e0fa82c6858707d416148938756439a1e2c3ab07890f0e1d583c287830eac1e0448587aa12121f1c3d107c50f961e883e487d30f441f4448187aa1202244c3d50911120e1ea848289d3154427444478aaa111a272c55109c91f7e44987de9123224c448487b912621ea438c89310e121664498858909b224c4264837912620da402c893100906e647681b8903723b440d48af91da22ba45cc8ed1171221647688d6900723b4401400d910a0032441c88511051fe644287f88fdf22143f74863910a218a3edc8e10fb5237e47088de919f238446747f791c21fda462c8e11189169648d85a49233246c48c48b7923622da42ac91b10a9212648d8848821f24c408748c992622322433c93110cd244649f893c91ab24fc46a48ad927e22b243ac93f10e9211e49f884691eb252447a48d39292234a458c949116121ce4a4887290d3252443448fd9222249246ec91111b9233648888cc90ff244443f48db9256236a452c92b11491fd649587f4904f24dc41347cf926e1f3a45ec93711791e0e4a6878291f725443c148f9929e1e0a47bc94b0f0523d64a387828b4b23f42d2457191ee15c2479c8f50ae123c64798570904f23c42b8482591f615c2411c8f90ae106e641281b8900f208c0dc47df904e06e2087c807021d00363ef800c8fb71f6c00647d78fae00323e9c7d300191f3e3e7800c902f076c2a7856111ca24fc40b815d031224f4392875311c6252443982ef06d30eb41b4436b875a0daa273c55109cd11262aa8448883b0f4c20e442187a6108220dc3d30835121e1ea8486a4ab0ed492a43cf87660f3a911c3b5244548d61ed9234a36f16dc8db529183be47628bec7b722f947ce2f691f2a35b0f648d651af87b246ba8dfc69f237d46361ec918ca2f30eb48bc493987a224e28a4c3b5229144ae01b912a852f0ee414b44578aba115a27fc55909fd10d61ec8434885f0f64217442d87b210b2197c3b7065d0cce1db8332866b0edc19a448f87b6123a1bac3b506e90dce1da8372892f0f6c24b449187b612421ffc3d707fd130e2ad84c28983156c26044bf8ab612fa196c3b706590cc61db833088030f5c20043fd87ae0ff21fcc3d707f10fee1eb83fa88630f64218443387b210ca24ac3db092912ee2ad84ba897b156c25e45678aae159a283c5590a0d140e2ac85028a03156428045058ab2141287bc3d921ed49d61eb9274a47f166491f522d87b648b28ebc59b23ad45662ad9158a2bf0edc8af413b805e48c409d528f820a0b148e88132a51b442c10e85ad082946e62db91b8904320840dc5269a4d240b2945c5930bba15f43664835926220d2435c93110d544ce89982c4a51308ec1b9528782d2066a942c21704324a0e00785730405409e813902ca5030a3493fc085049d20ce8d48832a4fb066c0b58542a4f7204449352798c3218742c35277808a014420a527580a216dc200527381a6033c0115271802a15e4100526f8936129c7ff521da43a297a936c33f147149ae397853f0ed9124e1ed8492a4d3129c7f05027a04e12847f05267806248bc2b98200a4cb16b48939263801e0872930c1d906fe497e0ae8188a4bb1284863525b8b22178292cc1db11de062440ec8931039495e0b1872908f6139a92ac73106e9494e04c9197030d494612483749ea3134c2648b448c7f190431f8586925f24c44974f4d9e9a29741a08a589e9b0d0c1a58ac89e8702bc0d14f359e9a3d0c0c181851e693d0e7a8817f1e85493e2d685dc9e9b3d3479f81811ee549362cc82770401492e803849d219549263c3878f0ed1) (ReplayFast.packedGroup 6 0xe0457054618cfe11b2a2fc44b229551762cf83e0a8b713ac8c65459808e0ffa210c07b0bda1082a2bc077014551561bf83991b61514e33986288d6f1bf425386b6a8a31a4c365544f876a0edca26c1210d3e0b82a25c5f30c45512631b8285288f216447d544590aa201aa21c59b040151063a48d12a8570ed41dc942aa87f0934125857500220802a1ec0f9055950ee1da83b9264550e634a82daa86f166413d91ea9a8b0dfc6a2543580ea028aa19c269040950c61b185eb240950be3499376a85b2e545c98381174950ae040824aa85310242cf803d07cd509e2d583fea84b1a340868484a82b50541ab54238d0e1adaa10c0fd0559507e33f82aea83b310c19f8d4ca8371a4c91a541994ae0cfc5585417876e0ecc1aa54158f1a0edc3cd83b306aa1c5aa09c031112950461da83b705b60b642bb940f8026080aa06c3b70772502e0228216a81318dc32f5407875a1c9447a54058f6a4bfe0ee92fea8072e5c6ae838d1a75500624684c28d331a7434c47558e4a1d529ffc09b03ae062a9fec5c30cb94fee3e7880902614fe62dd939da73a10529a2c0c526894fde0ba873b0a054fd63e187188193031c0648022a7e71f0c9f553f1a59e0f229f7c15d0e4a0da29f6c6f106694fae0f38566a7d3077c9b753e78dc2052c18d5327874208c4993487790d621da9f2c52919214f8e887802305960cc2684c6350cbd33ae9f18ceb1a114f8e6758e830c2238fa872d3e3212e1c0487253e38dfa1c0c84d53d996ae2c442678b44a79b4f3459f84d116294f5e9eb93d8a563171495853e18c1a1d629efc15509854f762878a50a7b71c8c94e53d9961a133458a53d789ae132c5a453d582ca066a85ecfc1127e42f208dc11f0236074a9e9c60f0c16344a9e8ca8f0c162a2a9e7c60f16b94f269e485250a5229029e4d3c9164d4f3626b84d316154f2e20985e2a793149c28f8c04a78f0ed40b481d2a78b05a41bc53a182964e829e1c30326754f06040936b8bea093a966c1e125994bce39492f2a65b05a491151e782be145c8f351dd8a62182c3d381db265a477494e535983ae1e9c04d936a8bcb23d49ac45e38bc615cc2f253298f4e077c2909350903318dc0608815103246a488889192651465e0eb88031036465a9ddc09b27754efe0eb87b30a464d429dec0c32777075c9dcd32d276f444c072486f84760de20dcc14b0dc206e44378318a6bb4d74072420f8076083a0d7c1af06d54ed60ed932ca7671c8c3aa4801a65620029d8c78f0dda1bcc9128502a75f0aec8bc53ad85760da29d5c11505b14ea60aa84c0a74f148495b487190e223ea94ec7a925394e961ed83d90a014e8e0b4819ea7431b8418c539f8f4e075c3068099246d1f7e3ef88baa73b01540734db58e4a1c8c6da539b903621e295bc60d256d4776474877d23b94e6601d85a124a14e5e01980b2902f14a440b539586d613a44428878a727057c2735391902221029c7c16106d1056e3ed8840824f049c0ad538d8f2a1dba9c5c7392713090c1bc5343876a4d0a9c3c02f24a6008a9c2c02f2707494c033538182d614f40d0537f8aea1604368537d8b3607fa9bdc1fd03fe00442ba824ea6f31cb412853778b261b429bac9190cb94dce3f1818b26e3206c447536f818603929b6c59b0da14dae3059332a6d316542f0532582ba4c929b3c637231e4d96427865ea6c705940b38022a64b0e3499253618d2648929afc5c700b6197491480e8a6bb4444403535b91aa22ca9acc9130cbd4d5e2e3805b25454d560b4920ea67b18dc06088bb1162201442c891323c64cf407247e182c61ca43f053538f0e1e3c3b7490f8ff2243a9a8d32b25214c6e3d5839726354d3e3de934d8e621dba9a5c11702814d2637587a0a68f10649a2c63d088d4d0e39a83770d331a643d053418c7a0a1a99fc1e524194cf612d865ea67700dc10253398e720de299bc72f0a761dba99ac3a11f754cce0608637246d4bae1cc92ea8c770e3431d533181820392997c797052d4cb629487a90ac14cae47489192222238c8d480c10c6e4ca68c88937044a039a983c399260d4c9e0ae93258e4a0daa991c5f504994c863d5931f8fc61d5498ec91111114c6e0ee809d25fd4c660f09298920f1f5448352fb8f6a4bea98bc1b125fd4c568d487faa6271ca420c84e8a62308fc300530fa21e0cca986c0c508914c2e91480e4a61314a48d3530783b214a494c51c98e76141a0adc15b0311469e0ed80992522469c47481b12222039236fc54d0a0918ee392815d075a14a43d481db0a9e238c4728873234a24441b583690312062c3aa8753239201d42f58687020a026c30a89051072216c4138237058a1b7c31d88f4a59318d49645305818611242048660a60715dc16e5301806602d297fc7e3259e039297ec63725f74b5c97cd2bd0cbd4bde30587a70a62057c39184190eaa4b54274481d903a251297ac1630e520daa950c18b25420392979c16309d14bc6022821aa53b4a742b052ef8b5a086a976d2cf0fc54bae3d587e2a5d316640ff52e782d61412972c635088d4b8e02d80e6a5c316dc1ff52df82be147496ec72309d14b564428942a34f076c8d348d19026234295bc7a725aa4a42873c72521ce18dc1188913235221cc95b8286a5b746a414352d982ea1cec28246638f2e130232ec6630eee197296bc1d925a5))) (q (ReplayFast.packedGroup 6 0x3b12302c6050b9555aeaa595270f26072c78786850d1a3c9476d83792aa955a63a386b0aacb1d3477e4d079a1a1444683555d821a0b1aa80c1790a89510607e802f246205022dfc5bf104d4886aae95652a023c7ca938f190b161e4c3c587991e12558478783d30876475c7928685244244ac77287170dfe1daca208ef4aa9f0d8ca85522184d23bd49108ecc841b168401d8225041948863a49220a86750cc1bc550184aa5594aae954f2a01559e6018099144d553e3c9878b0aae156401b94ab2a9d5596ab1955c9e5b3cb437f8eeaaac700dc926555daa02070c0e58091033655662ab85590a89540604881c303965404aae8ebb033a5562733d5631ccd556675f8f190f16155c3cc87150dfa128caac95639cda144460147df8fbe111aab0c55b0aba16842cf955f9d8a49d4781555d9e26540478c878b0f321c547848f250dfa128caac84e32ab7549c78755598ab2399aa80cf131e1210e491680910f26155c0e181cb0ab23c3c27195011c7a148c0d08be2aaaf17d431255558d2a045418382deaaa715642ae91aeaaa300fc2d183e4a2b71a14aa0915aaa9f1dac2a154ad8ae652b24a7c25b129d55362c08496aa9715642ae808d0bfe10d2aa4c69505bd551e2ab85590a8555162ac855d1482292420c8a42aa8704c4aa0d27b0d714f769ee9541169a14a45a955418a2214745ac553f8d2a1b4a9a0c0c5268154f619982daaa7700dca5555398ab62cdaa97d52f0ac154de3fa87e8aa6b1ed431a81dd2a674b141e455318f664a44a97d2ad0cc154b63da83c2a58b4b14446552ba63a1d4aa94c045005e45a2a93c55b0ab2548aa92c11523f948b6349922caa47045c24855218b3209dc0ff51bf87b646faa8fc03124994cee2cc933aaa3b15642ae951b8be610b2a8cc04707f54dce3de854127d54c5e298809b03ae1e9c1cc931726e5545e39d817506f154561cc838d15bd4c7e3d58723263d4b8602892e0a7bb29249ee8a4aaa271f0438e471f8f761c7aa88c1050d0e0bbc09891d1a3a20b1aa87c7030446173a35bc58d0d6d543649386b8aa170b1c42e94eeaa1316ac1fe5507a8ee1202a80c4790a125402a82c2f702fe456aa81c72f09fd540627f84e3087238c2a7fc5f50c4d53f633c8626a9f717cc21854f98d62182c2e554f78bfe10caa7ac28b043553ce2a1816b0a99107e03b85e9083d53b62cf8409007a0f92430d4ed10c153c617b916302fe249c408915aa9df17ac12d9204a9db204488654eb863a0872a74c7310ed5083e2d0820ea9cf167c20485ce890751dc241441f8876107aa72c31d05b9538e3058e10a9c3231c4098130a9bf1e3c3c394dd8d921daa9efc6f327bd536e2ba857308960ff400b8430a9b309040b88372a9af13ac91a54d58f6e1582a69c01d016d53460ec9372a99f03e405c54cd80120b1a49ac891126936de6db8db90a222ee2a65c85b10f9220644e8880974f2e9c1048b64a9931ec41e454c789d610baa62c57529871604365546781e6519aa60c279016d52f61c68d9ca9271f3c404544f881a176aa1cd41128720b8ca4993ab297a513c13d81f11d3a3c2c75a8ef129820f5434291631d9224842f588270b42460c78a54bb876a0edca5d54c184de50aaa5fc2fd28214eae1da83b706064eaaa49d4931d3952f6a1c858d1e2a460c74e54bb8d2a0c1416d5439857250e41828f20a973005c05b54b78afa15dc2f05467805a519aa5ac013003a02d28b1c4a10d0a458aa59c2a90bbd52c6305923680d3011c03454af80260074a53c0f9016952961dc83b30569253e2f5894ea92748fc78d548f8b3e1732a46d43110821fdca1a54878d26487a760c3631d9109ee760946d04f551be3498586a81b16041294eff80ea01dc764948d1e0909ee760940d1d160ed41dc83b7043215ec10b801704a64a14171859d0ae600e4a49827b290e095478a94a528de3bfc7708ed71d920f4420491c5294e07d475a8f211de2041434383631e520b1c782948f10c14a4e44e88229e5317b494991f284f73c54a068e8b044e51bc77f8409007a167ca4394a5076a0edc1dc82170432524c00b857b1dae094c0fa8ec9295e173c8bd88ff0052009c75a8e9d23ae09ec79086871e5152be1db83b31e99521e1db83b9290d52ae2cd830f0409521ea4394aaa95b15ec31554ab876e0ee410b94a9801e0802a52d4a51e2950ee138943aa94f0edc1dc830b250952961da81c103920edc1dc858b0b1a3c6c79082170432475ca49923f002e15ec75a8ed71d3a066c1298ef102fe3b241b18a3aa94715ec31154a18b3a0862a4fc5970d961604311549da812213c49b4d91867e3642a4dc5970ece1b2aa4cc4eb091d5066a0c8c3ca92f0d8c5575495801e00640a05415876e0ecca0a548f913a523c2185493876a0edc1dc821700320b842be8218a92300f40305439876a0edc79094391dad523e22283e4a91b0ed41dc948b8bfe023412954898fda0182a43c57304313ca62cf83d10fa2209c47685ed0bd611142188f28a90b17ac413547fa8fe2c72a41c5ed083d52061718354a8ff2c942668b20a8fb15ec218547b820a0bbca3cd47124f64432a38c58d05de51c2a3bc7d9113551d644b87d2a8e726dc1a089baa8e31a1c35b546f876e0ee42db8051043d51b61db83b9227551ae2ec8714a8d317cc8c6546780d2519600b80b4a8c7) (q (ReplayFast.packedGroup 6 0x1ab46b45313a6264d6c9a355f18d521aac55c481d8ea620740c455ef8d5e2b0aaf6c6ab0d52310aaf5c52b0d5e1d62af4c399170d579e2cd90d6ab9f1e9435495ceabcb14fc97355e381362e02af0c01d0032036266ed34719b9577e164915eabbb055419a55db8f121e5c38a5259a4b21582aecc3510e2d21c61d786e110e24f9aaebc14f092957561649222aba71f9c3e952c383b60e2496144ff8a0a13fc0b7921ea52f14b422148938f6e4a5c449492d922224b2ae8d14502ad573e2958758ab9b43d47d650958e9a1d2484a48f58e8223d2ae5c5a307d157260ba816d0929444e0aa833281c3444c070492583b20e6449255c791aa2222ae2c11b0929570e7c18407216d53763c8878929b957063d48816ab7f133c26a8b36ab7b476c19a55bb9c6a183471c55b98c1a3742adbc60d0c1e3802adac84d123d56bead78b5aab67014410d55b18c1a183c63f55af96aa134c59e55ad808a010c19a55ab951256a62668a84ab4f10ec22355a589ae29f2ad1ccaf0c16329aad0c3dd0829567eac98932ab3b102485b40b3803a02caacdc11b092d566617f819a882310440239508ab2f104c037559582d20ddaac9c9190cb141ce1b19072ab23020405b5493a92604caac7c11905b9563601680b6ab17078c0cd4c9b984631ec3088c9aab13011c1fe55878d0e0414163558598d60e845b340098266002405142c5820a0b12abdc017049d456e250915a9e530f4c794548d84ba52320dcc5530371467612d919ca32717dc8c942d58b0a0b52ab4c6eb2af555962c79568a2c70bdc8b154f18b1e53c29edc50f27b5527631b949ca7c31e9c9f052fd8f6a4bf2873c38b21cd205e1c38816a2eb0bbc8ba51058b4e55927a8cf51220948f60ef923c9e570bbc795471f876a1c7aa82c02b2a0950c612c9430a68f03149a3531382c64c4a984c3a126114a660ef9298a31f0ec48c7557f84b655faa0ac3092829560e1ca92d6841f089410754018dd650029f7c38d27dd4bae0ec92eaa703079c9c049478e72251a48dc1f31235224e3db8892ab0300c489353c184e64f02271c12509c555fe03a85eb046d55f62758432aaf71614316802307e213029d4c6f3275155e62d385a90f4155de34a83010da153d62d694f4aaeb1b6c18c55738476545a07bc01d002603dc0cb80b4aae305ac281556f809e0feaab6c1c5037a0672ab5c5f7086955962f785910b0d55862d783fcaabf012c0e95559937a13444e1555396b22c5c2688b40aa9f0bfc0cf5415a3ae47142ca9414aa971a6416f55278aba03340e954ab87ae16dc8cf496992d2161aa42c1d903ba26b2a1bca3d15f204a4558541d86f60dfc5d04b9d86f60dfc5ce5105a20a2d5a9e1c5ff011a14fc21953058c6a030c447888d100622e448c930501cd4c0e3238586a47b03049db9290929b1edc4a6522d8c1a1e9c32f5221818618d422451cd83da1f2c2b35167811613cc219514781020942899c7b90e293bee28692909ddb07948cd4ecd86822d5a162c68705893b162878b269d7712bca124eab9dda10141ee85bb1d563c3c75d8efb1d56049476281071d991b3634a86cca22b166c799c30b03fd3cc634a82df1e5f09a41bc4ef98b363be2796c59b230134dea0e8d369e570414343913328e13c3e78784a71e493c3e24e8efba45a3c3a766c59b08f207440e58799006201147678e9b2826080477a83311db6048c171923d042e1a34011823d2302547c7668ea12a9e3c7a2a3c76b0a8d3be618582029ddb156c2ae955e9dd329ac53384c514c93b9607e923a9dbb0c2c9654ecf8616504a763c0451d7b00b48b34ebb882a2c2a756c31d05ba0064a754eab8b7636da754c7e710153a960cc813e9d37166c18292ca9d33045401981409d2f02041274e95957e39fe2668aba9cd3155c2ae86791b2936de2718eb89b2b03e423944e389c636540cc95589b2b47347504d0783be445264bc1f30b165212271c7930f163b943b78d071dca47342718c971d4a3aa43a68e9a992f09d401b94ab192e3cccab28f30992f325c3a3874b1df5325e79787491df1138e68380371dca473478c878b0f3236dca55912b0e2e138c7528f2f1e623bb437f8d13192e46042ba91471d9e096477c4c979dda07443cc83331d8e365418a8edd022a0c0c98193c289c71e2c3cc80371b6e52ac89587171e32155c74a8c972a4e39a42718f2d1d0a142c73a44e389c63c6473f95531e5539fe37f849f1ce939a6775955309c63ba264bc1c322561e2c8cd80372956156473f8de72a4e3cb464b8eef093e39a264bc5590696325a74ac5570386072c2ac8eab1d32068437f8e851cfe144460a4db7806e1e4c2ab81c30396156413a82691d4a0de474a81a11d3636dc1b18e971d23045418182df0aee080a683cebb1dca3af4a1b8ebf0e8e1e4c3c58769239a3a4401a92211d763af48e68e910386072c0cf8eb31a0e096475680f900e1341e2ab85591a0e2e32a1bd1cd1d2200d42cd82012443473413a8e909dcb4734772923f1d213b962cc80371dca09c41004ee583961e4c1bc8f190f161e647668f131d423bd4a1b830f06060c2479287170eda3b6c772874b06c61bfc6dd51cda442547475c8f191e3e162c910954b0ab21574a93956b1d9a558478781f304b617ac1ea88f1233a225c13e842f085a005c2bd91cd1e06101425789390436) (ReplayFast.packedGroup 6 0x56ac546571f94c22c94b8ec34b15e95c6e25a8496ae3300c48a157179ea2592459f5715898a2a12b1fc22b106a222a4d2c9a5135211ec4cf4cb78bee10b25c1ccc5196e2e0a41bd63f22b108b641b822cae23169c328570f87d64ea2b85d70f1cd55c266ed8bc10a223762b6ad2350a7e44ba818c0fd20615a9644e8926a06319bc818561386962d5a1a0c34118a540c6818961305361184b16965b0f121e5c23396652c5e14ecb6f96d52bae59bab09c7910f12584cb8487972c265b94b6f96c4ac2740c4b8594dd0f221e243b586c52c3a1dbc28482a501f2584cb88892b05365a942fb95cd2d7e5c4e4a68b20ae2353743c887890ed61b14b0e96b52e225c4c0a89202ae270554b8845b18b620862b88c797060a0cc2b87cb3d2e1b13145a352af8f664abc32f570b84ee40c2627cc6118ea0d0462757098ed61b14b6256f7adee5b0ab7cc2c924a949c67a88a64a0635be4b0996f124e240c2b83c5a71e6f16542ef4c639e8a088c79b4c5198fa318c1a08c50a64b14243b75031a64a0aba7acd0311f12088c7ac5031844e088481857058b2a5872b09c7910f12584ab81cc63129a31e2b80cf6b2032089483f56ff8b5e114432856cd998232d426b8b87970e5b32b7ed6f725a539c62e485c71ce15bee2e485c716b55be62cc9302adef4af4b60548380f6520ab7ac4a71e9d33465c48cd0ade71ecc957865aade307a41e756ef807e4942b52c41508ba5a92b76d09109424222b75cf4f1f0a12847be56e9806644bab73c6850d715b962d396e38b22177ab70c7910f121daca6e86c10c7d5b461bf96d0aa5f1ecca9756df8d8a44ca722c5c90b8e3912b6ec7890f2e5ae2b6dd0d709364322b6ad5612d92006424a56958d3e5a52b66d6d5178932d665a8bbb19860e246cb566fab7e59bab59d6b32d995b663c887890edd4b163da92c525ad5b5e8d49340adab367c1c48cceada714447184cb5ada60e541bf8cb4ada72e041be8baaada30574a685689ad12293ab67c60f2d815afeb5f8b02ad9b59d457f4cb786fe0e5465b4d998712366265fc79f0f3a2ed608d8490971332fc5c4837d17695b2e2e18660ad931e5c2d7960d2ccd5b1e0f08b109d9b3b3456b56c5a79a2c4459d84d516ad5b0e3da83c89b271b646c956bfad7e2bfab60c7b50cbd4ab6956865cad7f134c57c56bd86365a7c1424cbd9ea22be25c3ccbd17660df45c356bb8d8a1c5ab5cc6c50e315ade3da865b257a4b4a65fc39506fe32fa65ec39506fe32f2b24d649167558a692a962924455696ad28a88ad6b0f5c20a56b3acea076452556b1ad620e041cc8bb2ad6336e41bf8c0ead5f08ec9e256ad888222b447253258f221e243b594dd0d82481a43dd3b510f64c9236fc16f0dbd4e6e9cd838107322eda9cdcc1506fe36ea8f3c38522f24e6c8f356ab8a4a158295fc7890ace14ec85ec5f7089a10b27e0c1df257d24fe7e090bd127e10f486052bf8136149c95f49f994160e7c4fc56a98c161d52b53c1bd0acd5a962d78650ad470e141c38bcaad4314f4973569f90aa21b2b4ec39f1b7137266e48dd0ad3717bc31156998c42161ab4bc9110e9d03860708560ad2b048424a47698a761da2b49c9b513760d1c4e65641859259041bb55cb807e572aa39d47313995a46b4883930732274ab48c9e1072227faa32c00f28c95a3e1c38baaad1b06f4199555d8d0e5572b45c13703355a2651e834114715a1e56f8341158d5a161c28d96ad070b24a6c559982d256641bb56818482023ab3fcbc51b3e0e346f54e7f96b659fc5aa4ae78c16438a40bc4cd1cfe2d2c5738817148d59fe2668b46acfb16bc200567b8c164a726f4c7af0f6237a2b30d661149d59e656c8341160159de3058dceaceb07840ed8a3cace742942058f70ace30e7c6f8566f96162c342648b14ab7f56fc59f84c7169159b628885231c1959ae9d493d6acd3007416f56678b5e0fe2b32c1eb0acd596e2b9965aa0b70bac82d5663a1063fb41779056acc304a459f53d98d5a57c45a053d7a7ae4f62b2fc6c1248957eeb0595faacbb0dec1c883931771480e90185af0829596e2ba8650acb347d48f84d938db6364ab2bc39107263052609c3910726304ab2ac5f70861594e03f807d03a55946007801101b1593e02583fcac9b17e4127564b8112074ab24c4cd166d591e5258129157d591615c9178ac870b249119641838a0cc2b1fc1552c120cd26e4c51d1b9158f6306860f1ad101c601a8070ac770b44aca56398722479ab1bc4d114f958d615d8a78ac6708249f356319172223ab17c5a70bbd58b62be85810ca1532ea6583a496fb2df45bd837f19452df61c8837b16f958ae198832f02a2086ab14c171049d2076297881cabf357e4546559f8f5a1aac305959f0e09589e1f584baac4b17bc312562382d258861648376ac3f1e443c4876aac3b169c2ee53038bde189a325c64b2605586e54184c7150958661cf8b7eac2b585454656178b86400ab0aca7d09aa2a0ab09c30b0ed558461c0836aac1f00cc09e560d897e12ec0a983fcac170f6c1eb84baac130f6c34f8586abf357e45415607832202eab02c2cd0661580e8ac8354ac0310040278334abff170c2e48c22abfb29d45418129146557ee31684c0abf3134c54455f782d61252afac6ad0d563242aebc4c12bae12eaaf9ce251c2a1ab46ae535b9c92)))) (q (q (ReplayFast.packedGroup 6 0x505c171830b1e421a1c5c88ef104661e543c681c103923a740cd817f174e0d8c764943b1e361dac3a4825d1e0a33c25d3c27b076a0edc5d34b9193063b5c13b826904ea3b0478d8ec92a163a724c1cd1d297e3b82119cc29046652fc76b423387720ecc1198e8b284230a477894151d6a0ed40e081c9077209d47608b911d3908ce61494151d6a041413d81f1076a0ee41d9803b0052305c4c18c2b044a3c548c18e9d1dfe1f6c420941f04aa09a41198ec8982f09ec1dc83b31d820abc33f8f15044a30b460b8d1b86fa3bc2614c27b076e0ee47708d1b1a3a3b5c18a8ec118523c2e13d822104463a2cac08f149d8309a47608ef09a3b09ec1da83b7289a50e4a5d93ab1e163bfc7908eb507aa041c250802b05ea3474745951f1e3650ac7784d1d83e200ec9fd4d1b9dc20ed41db83b90766346c68e833f18555f96015817f014550ae1da83b7289a52ec9d58f0b1e4253c475a4f05876a482ca158f0508763a725c8c19b02fe2e42bf1d005093a4322bf0c1dd13915a66b4c876aafbf17ac30b57dd97c238e42948e32afb700dc89357d983e601d43e756ef83e25bbabebc0fd05615d8e3d5860d2ec604ba243c10709421a1424357d583ca067a4a4c51512913a669968169241a3a640cf53938a2e4e4a9aec0c126b95f4e37384baafa30d4c8cd464d877219343d057cf83c602bc0d041738b560fe20b7c17302dd5e560169794af9b1f1438e57cb928a1d42be4c30506ed5f1e8af97c5ad2a4562be1c5970c455f061a88eecaf7f1ccc2c384250a095ef62e2865aaf770cdc41e57b7869a20f2ab8c6910d2655c28e4c1752392124cbdb57b982ea5ede39d8376928b251444887e2af6b1b9c9085129926a1c12244c5930d9504362a885531e0e3c3474f810d091244a420e57a387b2165cbd1468faef21a4c34781cf097d538e70a94e31be905be0b78022af67128c24d8f1109d63c32699cd33053633da9b8d37107895ec697c87a0af5f071c28351c982ea4722399c7330e6e161a896c01122595eb63058f1caf5716a43758586af530a6c90157a7806e0802bd2c1c5097d5e8e2f98586af4319a43d0579f860644da6d9c5550aa201ec2f684229a07154c2a78db31a060e2c73d441b8af6189a0b0c41b02c214cabcec7c12f371b9c38a5799803204f2a60c0830066530220ec5550aa21072299c5510a9e14cabcbc5510aa61a1424057958106008a299c7470a655e4e466889a883715542a885e9083551762aa855328b9107603b841caf23060429a4161a272236203cc83900f208e40b087ce80bf009c02f578f8e92163c3094eab818a3aaa449c1e1112501ae018804500d55e3635e86c30c95549e1db86e90f4153de04694f6896b12d4a93578b80a25e2aa69c5d50ba2161a876c01329a5087e876821ea08b411482584091ec1578e04e95e2af1716dc1fe578980b626d2bc3c6ef098157ce2ba85e09ab357ccaf78d590d56384aaf7c6a92bdd5e1634d86970f415e0e37587a10d36130abc0ce391ac21aac71b577f8b5a0872bbec2bb23cd5dee0eb89be925b24b490457798d221a3c3d0577783ae0e8404c818aaeeb166c36957738e4614543a7577183ba5dbe1cb87e2a5c70774971576d826e04e493952a7818a4a9abb5c63d041224dabb4c5910bb55d9e8d2888907815d9637286e30b0d5d8e3be8750ad33186cb4c57618f8a0d4c77652798f8249e437186bd0e2d0c660ee8318aebf1ba40aa9113097e0cd41a791daa7e31764a894319a7e2039a15ec2bd06315d5e2e99756aebb1cbc395878f22661b0caeb83ef233d5d6e01b81fcaeb3109c22b57578bae467a427c5c50f5a03048c8884f231d5d5635e913280cb1b9c260406380ca0004031560d8c6e03049ab4c8d8ae615dcb0695d7092a00641fe4c71991a31c2ba9c3f92cce5d462d987a0ae830314ba0574faaf2176aafad5f51586323c3578c9c988f170c623574da4160a5aba5c1dd2df94cbe9978334ae93012c1fd57478c6e5b2aba2c38707263672ba1c1dd0fc55d0631b865f109e0a22b65c7ad2d953aae31e93451d560a22a23c555076218f4a238288ae7f4fc4072573d925a1d42a61c59729861892881c693091d32ee881973d19520dec65d573d871e0df469f51039992440c6a6573b8c6a5bf2976d2ed01d15ce631a812eae6f1714a9a57358ae615ec3125733907a0adab98c1c7033d323664785c319195cbe0df81c7015e562cb45813901915cb62fd842cab7b05549d49159240656f2b95c35f22bd4be62ea85d1233d3aae45c8856826b3aac78c412f8f6a4be41e14003826a000c09757298b2215ec2f8870b0bb95c9e13694fe89d3106431a87a70c1614643918659123a221445c84e92e4b06c42235723820e041483456e987022d92b5ad4f32b161532b58c44d229559fe19f8ad698ab2d9c635838d18a9597eb58967eac77148c2858bc2ac0b171c32e51638b1e458aa78c02b29e1579e0cc96e89bd31eb46f4552586065492af2c72b2cbd56ce3769604a8931664af3530d8c7a4c32a00c7352c754d9e39795e4a2271bcc88952038b6e56ca6c6c14f28011f7e2aa87de9b170ec4a244d8587624d9a6c1d6b5240531466288d851b06373a6c2c33f069636326c1c3431b09313e6278d8b06860d2c6c14d8b9b160cfc6e1556188a25582b72c6652dc95c861a58b3eab57) (q (ReplayFast.packedGroup 6 0x7a41e7834d15720e6c778826184c256d432d41b5836a08a61558b3c836b21445a082a515061efc56881e9035229141d981b52fa22ae4532839b06760aec6c586d70efe1b8459b82f91dae082411442f98ab6259c2dd85c716165d743d087152eaa5e3435186c316520be490388652dae2a7a15dc7bf03d25f4455c82a507660ae415d8ae50e62488c92a83cf0396022414f964d26d61e84384876a9b1721445a081b514ca2b443df81e92fa22ae419d8d8b1daf0a7c54f4d8b8c6e082476b8284836b2cfc4288b410f5a2b4436d87bf053e2a7c5328637041217141a196bd050a06d442991a91b1624bc48987210e0a196c35186030ed521464288f21854a2a0a422c1a9108a2912428c2ab167a18340d48a4507422b44532829f153e082431b828510a2211c1304f1b8f8a5f42422c53116350a0e2b9857d0da506a60d48283167906be10c82170af655ea0d4c845167e5d8455c81a91682194c58d81af0c160a6414f8a830c52270c1ce809d23da3eea78ac39d256d3c163e28eec908b2114141c2a105053b869569290908b29944228a83167a17140d48b410c1a0a0c14f89c30cba24744758b1b1dc22cec29292909dc3270c4228a83013a06a45a08a65167a1714306865d123a22bc8e68509088521de858825b208521d62e290ae908b0a64141cb1b035f2a7c0d48b4103ca29940d78a83054a0a9c4e18b3d01821e9c31b860b1b0a5024a4e8ad1122a081c488825f167e17141418337079a0d3455c95f12b3e1dec3a785090a4a159c59d4283907a444cb24425f8f8a5f020d7c1a9168218445328a9f03ca06bc41e919b16761e8c3e287c90a4a2cfc59e86370b8a5bcc0d596491b0a0b0c56841af83522d04308825514ca2a7c0f2833704be2ae41a6976115a22cfc10486db0f4a06bc5728169108a21d44368855254e463c1418b29167a08bca8b83732a9e117c2a14875a7ce54e443a48458db608240d980c10636270c43682ab12322cf431b97bc835f0e2c3928231035e06c40d9836b10ee0c6a12fc1a9168218445328a9f073a097c572872504623b841308b3d10962114155880310e6270c1b580c1013a069c072425f85c609540f2816904bd3a6633c862884bf44ac8f6819a835307941e781a91572097c4e182a5053e0aac5418a9f14ca2cf478d86371636183c7708ae51d3214242a08b3b0f664abc32f81ab25b6244a770c637070609844228847235221cc48a8287050a06c4104836b15a21dd41a8865b0b8a2cfa12fc1a9157207941e787bf01b63c8459c8f05054e0a845418a9f14ca2c6c060809d1dc23c6c425885704be0a1c1419341070618bc1048b2915ca2b442ae932d06421c7a770c0c1100622e4071934700b63b845944f0583ca1efc06d8f2116720f3c59e9239153e3c1431b8ad106a23c545328b3f16521eb42e28b1b0cc24d6e8d09346a4732c6c53281a915720a6454181e50f7e036c7908b39079e0274307923915ca4d5474c822f0a1215041318b3b1096077c94ac7b3252948e61c18267108a211c4398915275e197456885c506a22cfa790c16b26ce14fc8ca819f29820682782c1e5167a299406d87bf153e0ac410480c10c6e0a2458d885711d63c1459c816b0a7e465413c81a09e0b2cf477d8f049e3708bc118935515c93c569b98b3b03ca0f3c1a88b3f099a2cdc379815524225b1241ac0d72f0a57120d4c1e5079e0cdc3df834d2ec22b445328b3f0db606a414c829f05422a0c4e18b3d0b8a20d4782d37316753bc63078b1a906b1eb458d860f0cba245c48e892f11d61c1477d86a324d62ce20d4d761167e29940f283cf069a2b4454f81a9054a0a9c4e1884f167906a67828a9f0f7e07941e78ef115ca2a0c118834d15a229941049761167e0cdc0d489c305562cf42e2863704530a144298835045106a654f8ef115ca2a0c1188a6504121b6c19b80c10506214c42b886b11d60c6c0d48f0b0a12150459d87af0ac13c2e89581a29e0b2a7c3df81e5079e3bc45728a8304620d345688a6504125d8459f86db066e024407c89c301820a0c429885710d6200c18d81a901c93bfe12580852c953bc63989355265a566418093c10ed53b8622d8b0a90eb05a418b831b0572051c1bb8373278e1ce494041af871608c4392828310a621444358875035e0c6a76bd69f062d3b262938b1a9d8308240608637126e4c540734eb5869a444a3cec7910f3a1e24abc91989d3b0d4c745c6c50e353a261a88e878dd21c72739c4ed091d3916b768fee9aff15ec2c082df2c553476af68c489a375e04af7935a92c7258c0114c7b964a0d1c55a4c4d8be610ca625d5d103a530b6365857d0bb930a67228c7d0b8631ea60dc34b1601305e5a084c91695260e30786111ce51e569e98d0f0c223a1a345cb1b164a132458e46898af615d42ee43bf8b0615e431143a98af615d42ed4315a2b2442a161d3a92406444a160c6e9066108ce165832c82174d8c0cd410993063b5c1198e8904f60ed41d483b707720ecc3ca8ee1062a2e4474e8ba704ee09a47608ef11e363b246bf82e528620ef41df828104fe20fc42f82c10586042c084868b0d1248e25d3c3b313063b5c13d87951dc20c541da83b71e16312c6268d1b18352e4613a943c8f2b260c76b83b90766505475a8105282e0b8c1858f210d0e2e4415680f913063b5ca0a8eb5020a) (ReplayFast.packedGroup 6 0x17ac963847101b603f47b3840700ba1f943f488390fa201e43e787f52afe0f9408180a104fe0a040bd87dea58f19fc836456fa0da042476d843d20d610ec833844b2a12005c027842f09e6074c2b2946080db41b421d906727a6405403692c70c0a15bc832844b2a12005c2174605810e113c217456f887a41ac036843b20ce405496390bd29ee0a5c2b7808b22ce10bc2bd857508be177a2b7c43d20d615940848edb228a10ec8338563258e42f49ec9069095e53dc81a807504b6507cb9693fb02f218147b38027080e24e444f87f90142036c2b7541f887a41ac2b1845f08c250542ca91c51dda0ad2963c43d20d615942b181091db610ec83384eb09e213cc29e92c7089e4514a0ac03702794b1e76d810920d210ec83392c720ca00fc25793fb039a12f43028f67004e101c49c8bd3113e026c3f7805ca7f73b6c08492c72af245149fd813d225a59bc00796552a4e312a9fdc4bb0dce44b4af98430a58f55e4ba995092c9e054c0e9406da02a042476d843d20d610ec833806d09c213ac2789069258e4eac8aa90710d0a126ca308445089641942d1803f095e541c1f452c78cd61134236406d83e210f4835843b20ce53dc2a190350bd601b4963867b0ec611b483884450896163c83285a3007e4fec83494d7280b15f42bb85daa7f741941e8868527f54b1e036843b20ce53dc81a85eb087a41ac2a190bd03e2042476d93d920d20f5496387a10eba5cb483884450896163c34290650b4600fc9fdc8f1095e225c1f452c78c061e3c2d492c70ed501b621e906b0a86180c3dc806d0f1e1c1c3b5406d8876419c21e906b1db6042485e85430f724f6483483d529ee40d42f5807504b615140bc81f107b21e842fd875d2e5a10cc838844b002e163c34290651e42168c23b882701b601b43f88f67004e02829ecd78529ad4f4e9a4906ca78313c4b9653ab8cfe178a9a4c5ad0d631654454460581fa15be33f8470801712bc2cf83d10dfa126c342856f0016001c1f3889b0fa2225c47e88ff11e21814358456f8d0a167c2c784af0dfa121445f88bd0faa2484a7c412d820e0f54015803d080e12bc9a4856f0ad60f9c44f88130fde0034096809300b94d26083802b007a12bc24288c710261fbc096809b00b94cc6349930b89d61252976c59320e14b6e17195f4a59f11ec3be9392a56f07741ca809925d94ab696780e2a4730dfc96b418b82ba0e340c54f218f7219acbd84ed78aea16043694ec9a85a5974b518ba89d3b164433886229b171654171820290eb160424a486d8ab64d22432c69905c121463d394b0909715dc31148458522086a074c4b90801038e07181ab01d10c5e0e28376836b1eac0af851d29a106a6061940481bf0c5c59e8d8b109621440da89c314ca211454181a9148a026406f8b3b10ca2cfc3e281d701824cc43fd9111235223a42b0877705123a241048ad09097037c4258b3a90a30c5c33f8b3c81bf29940da89c3062e2cf41508a9f018207b42328b0b0aae06a4522805b00de2114541809901be1fec8d480b91636117c33c866f16523d1cbb593410c222b444368b40908b214418bc875167621145418865167e06a452281b51386075c14c8a9f107a03041a88a6515a2463c42b8803062e039243ac1b5138606a452281d7108a2a0c42591d90f660a6454f932b14c9212e0d48ec9148921160da89c30352291404c81d710962d041d087a70c1a4c2459d8a6526be2c2c422919708b224746848b28909706a45228865167e1f1443a8b3b03da5f4455c839b163607b40da89c30352291404c8865167e1f1495d884b0ace14248cb4875836a270c0d48a4510ca2cfc58d860f0a4e3b848d385bb07363a7455c4865963606d44e18875167a219454181a9148a3b5c59d860f0a4e3b842e28a649daf21d459e81b51386219454181a9148a02640eb8b1b0c1e29949af85c51616197448e880301ca030c22c8b2890eb29940da89c3035229144328a83013221d405c89c308ca2c2c037805b0b9219fc7a24875836a270c0d48a4510ca2a0c04c81d7167621d447491112662362e1508a9e90eb1ebc764856090db1efc117823115ca1cc438f83750642466a432c85114ca1eb42e281b5138606a452281d705322a7c0608b1b01364c2c8c84851854e2cf218bc09b163508a6398881e836b3c8414f8229167e06d411781a9148a2a7c1188ae50556545c59e8b390f5a18dc4288317168221141d0860d276629944a085c52b250c5e1558b3d0c6e08a459f87ad036a08bc0f487bf2df21cc492a83cf15a20ae4180833714ca082436d876b0b8a0c5c301959310d921460da8a9f04622b9412a88510e621efc974937d0ed521460d48a4515720e6c1558b3d04aa08a459f8b410d9e4f6430690b12e6a2994925887485f35cd4925422983d21f14be8829f04522d041528a83036a08bc0f48a9f04622b949079255079e05b41a882dd0aee07fa114c2291e4109863d396a8845308a417c82611dad0be630687a7157206a4522839f108a06d4117875527662b94a8b8b3885771f140f4919a84c318dc4a08919245906d6790829f153e0aac59e863705762d043d381b503d206a452283a10c1a0be48cd87c504c10be61a88261967e29942e2826085770a7c0da81e905760d441e742bb967e0aac59e82a5150606d45328a9f0c6e1eb42e281a9148a))) (q (ReplayFast.packedGroup 6 0x4554927447f81fe10f4835856500be100c21d906709064194207840d08963d9c8368473004e162c329847e8907081c035801701fe10f48358565037e06f402f84030876419c1ee85a300a6104c836858b0c261f4447f950f20b20f2c82e825d0906113422d87d3856a0adc1348296890711cc21784312caa194c34084eb0bce120c8344613927255442578445298e41a2035c06b1ece03fc2e6c03100cd120e2cf858b02123b6c00584af20e224e4bbc88990fa2242447f8613291e172c39f82230dee416418591f080d703fc21e906b0aca017c201843b20ce120c23984450896419401e806b0022004c2e690150fa64fec420889d07c612b4257906909d65534abe47d38fa6085a2e6c43b20ce03fc21e906b0aca11cc2259065007a11342228027037e017c20182072aa2227c3f788f1052e1a94134905907960ada035c43b20ce03fc21e906b0aca120c239844b20ca00f42268445004e06fc02f84030b9a554444f87ef00d623c607f84030d4a41641e582b48d4b0884030406b840e09f414b806b20da09a489345cd8876419c07f843d20d6159424184730896419401e844500be100c80a85cd042e08749fd859d108222741f245cd8876419c07f843d20d6159424184730896419480a803d037a173435287d3837a086c15a85b507960cc2352c43b20ce112c832803d07a21134222802700be100c1ec81091db60a2c9fd9035108207cc03a889d0fb653b41f1810120da008c21384af20d2125c2bb97850d2e493c38983308b9b10ec83380ff087a41ac2b2847308964194222805f080612b48af83e30796227c15a884327f5120e013805500be100c0848edb087a41ac21d90670ca619fc337845b0d0241b42c5806d20ca11fc80a9275251a1bcc8ac87a109d65cb223fc5a10076089490a85cc80db19fc02f80552b41017e21e906b0876419c036858b00be0044046903503e6096c2f587d308fe1594241906507a2101407f846f08ee1114329897f1ece53b444c87d1112e242447f88f10c2617342e586a5044e41c477c905892ff11fc07f915d00bd23deaf189ec8907159422580ff08dd11fe21d906700be021c045801702123b6c21e906b03a611fc832844b2ac223dc1fe84b90af610b427887a10ac61a04236447f88fe40544bf8f670876419c02f801d00da10f483583dd09061bf4838933120d212bc8ce4483844a009c2c5917a88ff01b44bf8f67081610ec833805f0116021c0848edb03a60074008858b087a41ac241906508fe089c82c8ef922a241c42be800b261641a223fc97f1ece10ec833848320ca00f4036840b004e11fca44884088ff01b421d906700be023481a897f1ece120c832803d07a2081c20580270116021c0848edb03a61f4c2f581f3003a005c039858b258e4fec3f894ed18de085c2be889f112e109c0aa8497001a11fc478497f8876419c02f808b02123b6c00880fd256923de225956e8fa716842cf90150906419202fc06d00be40549558f67044a00ec013843b20ce10f483587d3206a16842c58ed51db2102c90b93d90b9a173c32b86550e061bec03087e51072446ca77820f274221ac47b897f0e4e325a9ecd2ab1ece01b4205805f202a089401d80272429485e9558f6700da102c02f9015044a00ec01385a10b164f6483886fd242d4f669558f6700da102c02f9015044a10ec833843d20d61f4c81a825b27b24674225846f08da0aa460f53d982123b6c21e906b0876419c2b293d909d6181408d9330a7b310f4835856325563d9c21d906700da017c80a856f02123b6c8ce94db08965d4cb64842f10da1e8429d86e70d9546762058225004e4194a14889f0fde524289fc4ad092d1f4e2b785ff2296517c8b3844520ca4f6413e806b25563d9a23ec03104d2510a035d4ed227e083202fc43b20ce120c8328207087a41ac2b7806d02123b6c035857b2456459c21885630d021114227847701b603fc07e81d321de3d9c204803d29da11f444f88410fde4fec02f8217044e0c8c82c406b80da10ec833848320ca081c3e9884108fa3d9c07e806a88fb22742cf83d10b1610f4835843b20ce009c01e94ed28521114755914b085e40d427581f300ea4674834847d0fb51f4e103843b20ce10f4835856f27f6086c10c92f1007200647b392c70fa640d42ff916727b11f4e21d90670906419403694ed112e009c204859f07a2162c21e906b03e601d42f587d311e21a0ca0f9421092a11fe83493df08fa11fc70b54218d060f64275842520d2161c342859b20e1507e21784eb20d24f7c23e8e04a58f10ec83384451d56452c96353fb84fa0a2c963d57f206901b6836806d269240523f8c43b20ce005c046821b206a09f4abf456f8bf613c4219448388965e2a081c5d52ec901b621d906700da113c96380ef08e101b60368fe9087a41ac21d90670ade41942d1803f020611143f890350bfe0234a7b957d09c25c8c83484af093a120c1f453d986ee522a3f8d06d0cfe10f4835806d1fd200ac2b790650206111403a843b20ce4f6412d87f0a7b300fc2d183d103e21f4c44b83e52556101c7b347f1889a5c8c27592ab2e4604040848edb0fe211dc2b193d3af0a12523f8cf67088a00fc2d1802b01b61184a8080a10fe21f4420383e4820715bc832803f0b460f440f8806d1fd200ac76a843b20ce452c81a825b00ea) (q (ReplayFast.packedGroup 6 0x1e3c18b550f8f1e1e1438c55078f725ae2a81c54d127d5406b46919aa9f354ec0d154e98f1e1daaa6dc50d2625533606081df01c9139e24d84e691674d1c20c88b3115a11029dbd3b70ac1523e29d948ea98f18d430792aea5471eb406186350b8a4a8aa60c325043952fe0ef92aea97715544b254b18376466aa4ec1e5079d4ef604c93bca9230d4c41e548f87b20f6ca81463ba76a570431d548b8dce582aa37c6a92ee5207609486af103950e629e9438a8c3026c683543d838a06f40cf543b837e0a5aa1cc16b27494fa69f49315268143ae06b90eaa85b0b24160542b82ca04dc0cf54218bb25e72a0fc60b255d4fee1cc8ec89a8b3b24b2e8d44a7b314bc5f253a186962c12976c72f092913de3d084f727a54b1e3b2875f0f414ad622594faa53b152449f521782e25a023aac3810ea948562a2893ea38b1434293851f17f9467629481db25391cf6276873c9923149428f8c90a3130d54aa48334a2f70f5c1f7946f0dbd45ae2f785f10f4145062908c7e906f0fbc379883693c30e544f04c45988a134c621513f89a6299250cca1b142e134c50c506b949a04a456050658f0a1a8280ac6e91dbb1ee438e4ed58242456274bc14f0dbd3a263498494810b02140438600992f1e5c3c4871c95f31af4361858693db1f14744497f960a0e1c56f48ff9fea129c85448f1873e3692462c6e70de60d6a45ac7bf29d12206844849b21211fc680384a320011fbe2cd830f0da51f6e2d986e708011c4e2b682c68dbf1b9c25f46a5a006129c86a465b8dbe1522258cdcb09a6371a246c3d707de053c25f848d0b0d120e0aa8400890309bc74b447f84fa480a1f3c0df15f10e9e1b194cd04710c563b397c28503476c8af427f8f721dac3c7913284e717d4139914682f71d3c8ef865a825b29f44d8805b14a501e637995dc80d713acb4a405f86160c148af404580f23d9c0188109008a01e47b38edb00be494c8b4405f80be100c03c8f6700d641b42c5840f20ca04b4834800b20e212bc2cf843d20d610ec83384f30116459ca7b842f0af615d481a844507c2227c3e8884311fe55fc13e92f1202a543c76e9058825b01140848edb087a41ac21d906709d6181408d812d10ea459a096c109008a01e47b38edb24a645aa03cc06b008a017c0848edb087a41ac21d906700aa01e483484eb0c0a046c20a844b085e10b404585812e36074a03cc06b00aa017c20a807920e20f5423c802700d641b402f84030876419ca2f844b206a043c0f98075202a089401d817b0f9e5c8c096417b8fca0182096d1d71fd101e61ea847900d641b42c5805f080610ec833868500f24194a2f844b206a1bf408790150b42089464b9140821f0c5493a407980aa01acad0805e80d7017c201843d20d610ec8338413081a3d9c832803d00d617fc046914b29ee55f422284e120d212bc1f1889b0fb209fc02f84131ece1034832843b20ce10f4835806b0bfe0234abe906900f23fa48eb907080f31274096406b80be103483283d108263d9c01e8027008a100c0848edb087a41ac21d9067206a07cc12d85eb0cfe01ac06d809b00f240542d1810f09d642f4302829702360ad499890710b1e05ec82c86a50fca1f4441389390d0644fa0bdc3bb02123b6c1e6978520ba48d424b87491fd212b417b83e711020e9a087c05f081a419481a8079202a168c03a81f307a2104c7b3803d004e100c83484af07ce227c3f7800d0d4a5c8c23f407980d6036c33f807503e6017c206906507a2104c7b3803d004e01140848edb087a41ac21d906700f2210441f889d118a1f6c47e8101021e0a4c0bd84e109d613c48348483095e09fe342849b090105ee2d6867f081a41942098f67007a100c0bd928d229e005c2178433088a160434483e300ca12bc24b906882f73b6c084867f021e0a4c14885ad07b205ec19585950bba462437b827f0022080c171905d0502161c34186bf20e2163c3a486b2850317ec21487a10ac611ca13fc42f08b2150a0bdc1d30116459c2b786890e160b02087c5ad2276086c00b804d009215bc0e984f322ce42f434495270e260b0203cc5ad00d6036c33f804502123b6c21e906b0876419ca7793fb0fe20d8415a913b04360064026804903a613cc8b3817704be1a22035c5eb00ea096c0f9805f081a41941e884131ece00f401384031daa10f4835843b20ce25fc3f287e910721f4403c87cf0fea55fca778101014209f41b08179021e405496385ad227601ac1f193a92c5612bc37688f120d1043eaa8893904fe0a049a284b1095e1f7c45a817b021d01ae02281091db610f4835843b20ce16b48a987f100d6086a4bfc05f081a41942098f67007a009c309c40300b911fe82c806d1fd102f622680bc80db16548e2406b8092074c2798176808b10ec83380ff087a41ac2b2806b08fe40540289065008a3d9c0368473089a005c2b7805f082a120c4bf86130e9241724bfc06b08fe4054022805100be105407f843d20d615948328f6700da11cc2228019007206f4201843b20ce20e43e893fb07c60ad489d84ad095e0f2c19890690d2e23c627584968c2710ec833843d20d601ac00b856f08fe40540289065008a3d9c03680ff0aca11cc22684830b1e1a8c2d6800f02123b6c4908595249e080c37b870b05c60c4435986830d0a508491a90688907042476d907125da) (ReplayFast.packedGroup 6 0x5be00a816e821700540855363802a4d8ab97c0152e5d5c9600a9756ae470054bae52f9802a4be293cc01524f15c6e00a9764ade70054bb6530f802a4c3ab77c0152f19534e00a94d2adc30054b70464b802a192a882c0152209032600a80c8a7c700549f15207802a481a9c3c015270d18fe00a863e848f0054123521b802a486a3b9c0150ee5473e00a91cea30b00548c251ab802a46aa8cfc015233d443e00a910e8c5b00543164023802a008a2c3c0150b0d5bb61cc89252daf4c743ab56c98a3218d430587a70e46160c4a1874ead8314f48e64e959d2a2b0a25ac4b52a115af62ec86e72a25553e0e4954eab2707741e44d45872e564a4d1c4a313451d563d58754933718dc4cd479d87763512347c79f0f390af62ad868e8293052415e52e381864b8aa16c34f285903a62d980e89ce71a6c73956bb83c25f82b5cc031040108ce0a68232ad531b8cbaa5273802a49ca40bc7af102d49660ed925890e3154c4384f2983e63ca20dcc3af03710b5637682d4ad470decb51568b82ca5a2ab1cc1d92c715a5e3c78334ad1b41bcb40c0451f4d597629f97ceac9707743fd91112352223449b8777079126463d98990a66f1ef499b564983b64762b19c72f103d4d9631b87b326ca478ab05c88f078120ce21b8f7e845708248c78833045557d62e28660abe71eacbb855ed81860c62af1c6352ded574e0f092ae932707743da8992a667030c99955d183ba5b0a9bad375126556d61a585c5133956860e68296aa670774b9d531b81864c6aa95c63503c25bf2a5dc72f0ed952c62939318a9170cbc196878712d951ae3d3860d0ea150e633f85dca74b192414b535ba11212747f753338f620c623acc98d0e361ba41aa47578eb21dd43ab5315869a3bb2790c0151e414c163c7878729620dda96ec1e10c6a267294ac28b055d497e0419300a26b38845eb851d1c35436e37285b8a1b306fcb9850c58f5654ac1e149ab87262faa4d4c529129926962d196ee9347126c86244998946126486549a1871a3552070c1db0a4e026c07045018a0e1404397854c933f267c1c983911809267e6bb8399173526763da95329333164431149979ee210248524993a60a5b0a4c8c1df2665263e28f894c931b1f04a3549778c6e4d6cb6049758f8a466a4b9c7b92d7525b60de919a91af235c98a893692d71e443b649698dd20cca4b3c78f0ed925968668fc7087242fa4b1d0d7218610ec7e5495d866e3bb24adc37f0fc52556ae9806092a744d4a7348b7839a115a3efc8bd12425b9a2c2c7c91dd9160e45c888508325c9496e457f871a497a1edc1bb06f10f5e3c2919a877f5a5c472401592ce0efc00a948b2c910efe1eb83db002a12f40de83bf2c161e1c2b3896c8af31f0c2b34021867658ca00fc49d218900562c285790b0615fc00a8968803712647ff4015877e57b4af190db0f8611642b381bb274a008400d801f002a25ac4b288b712c50f6694a891c877f1f7caf995e3077e11941ec83bf08d6117c3ef95f3003e005405a94391322254c4c688b7131d254e4a987df2be6131c4c949538fbe57cc26383bf08d6117c1ec801f002a02d4a1c8991116e265a1dfc3d9003e0054a5387df2be6254c86c95a126e60efc3ef95f3133e268c305895492a756843ef95f307b2007c00a8467016a0664a1c937308b2259c1df83db2fc6266445b89ab0c1626a245bc419134906d61cc81b48fbf0f642c2857907b6522c3ef8199116e4dccafa86cb22da26844ce8992916f522cada47df87b2007c00a94a6895b0e6498c43d987b212b4b248966895b0f64a45855f0b0a15e42c1857f2bc625a2066c46d08ee033422b43d992da12b41ec948b2be50f664b389750b0a008400d8579003e160c2bf801507ae0f641ed84d512d22574b0584bd12b6119436b878f0f2e07140e683af12e6119c28384570f5a254c4b589652976258c20c80c30c6a4b9445b87830e461f7c4bb548f8f560c627e7c3df2619266e3da86609333266c3058998934b0f5c1ec83db2ba125561eb83db219212bc85b44ad895a119486d44ada1b6119c22c80210036007c00a83d907b6254c4b1896512ce12b49b9948f12aa25ac04d847b08323f3a256c96700360054010801f12c625cc25683db12ee0efc4d2860b027a5f8aaf6d5ed12e956d64ba95b512d926761df83d72c161e5c1ec83db097a073422b81c50f1e141ca4585850af226744cb899f13461b2c20c84e90c161bf486e564989a625d2afac46512ce522c4ba84d512b957ce2c285790b0615fc4b450db92ce4366263895c932326742638990934b50e42328459077e26944b583db0832265c4cc847b0c1643224d2c3d907b6436430589a5217543661eb83d907b6436c25790d8abdb13244b355e392ce13144b655dd893a4282ae8d0bb095e42caae2c09b247956d62698966ab43008400d801f002a258a4adc3d707b64f7c4ad47df87ae0f6c25e81cd07b2582c3cb8457038a1e3c283814729164f7c010801b003e00544b3896b12b625d44b283af09a613544b6895d08ca4dcc233897312aa258c4a9863502be10640eb80c30fbd56663748718ab271eac1e1418983b2057c0c4557b8e461eac3a955518dd24fd2a68c09929a1553e0e587a0aa9b19e415b55398dd20cba42ec363058e21748f953fb82d20dca6a2d3fb1a890c5e164832f065a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2609a95789e0704d48f7471f826a1c7a34cc1350d313bf609a93c6823704d408d4ef5826a4e1a777c13527093bae09a93429dbf04d4929493d826a24f2769c13524551dce09a87728e1704d43854ebf826a473a75cc13522a93ac609a91769d4304d48a64e69826a45123d0c1350f41074e09a81d29b6f07641bf937124c11e660ec83912ece58e23c5c1352f0a566a2aecaff098a2bea2add71b0e31156609a955f07f9155e3e1979a8823082475542058afa15dc2ef4135840a1e2c2ab855b0f3254741028559026a156c2ae84111e06104c5858b370aae157426583df1c992c361f38b4115770e0457247938aee17722accf251e1e126caad8eb88a8f2c441abc4c5161904d610281350f16155c2ad8799301508167348f130aae156c2ac9717040a1b142a14205840a155c2ad81d19572072e55f84c51575070e13a91ec826b0d5c6db98130386072c2ac855d026a546c91f8ea103363bd4784817f2a8904d60e883570f261e2c0e587990a8e1c54185859b026a3be40ff820700263ac41bb9189054a0a9c75f4eb18b361e4c0e595491d620de22a3c1d106ae1e4c0e587990a8e0c2c2cd81351df20d6c0ff820700263cc419a45478a8e070cc098ed28a8f00d477c87930f161dac73495471e25138e927833486af460c27183570616604c7348f130f261e2c2ab81c3039615640cd85471db7165433982770d12189a769c1cb033639a478987930f16155c2ac854689c70d5c0e19813039616548c0819b06a60c2c2dd833709c63bd42ab87990aba3ae4750817f147e28f45258a43131a4b7452643578b2a604c7348f130f261e2c2ab81c3039615640a28203001e004c01a952104d2066c1bc83570e22151a1abc3571da34bbc14e924e86af070c0e5819b1cd23c4c3c9878b0aae15642a381d10f32552419a8357054e1774747c57d0da1138e74784e29d7f155c2ae847289c7100c2718f19301e3c0a271c4032a3108162718edb0f26072c75f8379040a3c94171859b2eb93afe10282e31e4a166c758c26903fd0b9613791ec840b081417b8ef4840b0814c098eb8840b0b9417182051dde3b7c17b8eb1251236da757c01d04a1081617284e31da21a54171879903a23abc09a820706660b7400982db0b363afc1024eaf8aae156c75797169d7f1e4c0e58f2e9d5f0b942ac855b09c63b448df8eeb23ae3ac40e5849d0d2a1e4c2ab8edf16762cdc1f384cb06f60e3c5858ae52e2a4e24be144e385ca0b8c77a82ed05d6138c76991d71d61138e75f8eaf09c53b4e6db85930e220ae40e88799028a0d6c1af8335054e493a257c407095d3ace4e489c5099a2732757c06d1ddd0b9677e91d71d5e0b9c1728eb29d5f0b8ca1985950406004c77e8793039607fc13483792a92475c76982f11d5d60664db83391375565e17181449dfb0b8ca198efd05ea0bcc9448eb2a8ef003c10d4efda8660b8c9448ebf05e23bf2a19cdb705ea0bc4a1981351df950ce6db82f105ea3bf46db82e705e20b8c10383371da6166c3cc81d106661e4c0e5869505ba0b6c0099432a84b49dc10e493981fa565a257c4af127251dca12581794be0d145794e8f880e3a3ac0ac5ad0bbd604e03684e2b02319cc925580f8ab615740b95519880a156c2ae8f03081654647474939895e24e2c06c5c30b8e2dda6c8c34b1b215e660079798b0171c64b8b5809868a322ab69cb1f0a162c6a8d7cc7b15e939a673491af0ab646f68de8b1ca35f155c5904ec59d8a2c7a5f1cbe30a465b4a5f1cbe30a162f8278fc5810aee189a734ce69235e3c22734c43708723c7c7348ea0aa3b1c54b8b51afaa3a46baa5cc00f2971601e1359590a35f15642ae91af1e3e10f47505805801e15cc1fe58038a4a253241ac64f0aba0ee441a5801aff21c62a8ad51514760e0451e496d869a4c14b2083310f0a25b2bffc7c512da0b02bd0c4d1164119de33b97a0affb0d4cb78521980224862bfdc02d27055fe636386bf0b0d5fde54f84d315515fd6535913fa27e29babf9d20327515fc659984cd16555fbe343858f0e9217ac35c89211072216c1d34953a852089c4a957edaa2e0b82003c007029e12f2bf5c5930e221b329dcc09927715fa62929318a9131b9c38c533d8e46147486249258f661982486c43308ad22ee0609292900b1474492428983be03043d98637117622c499e8859100a238c48991e30512039c07285612812198401d8027087a17ac2c5840b044a185ca44890cab8b149cae25777a34a5ddabf3c63713395f862c986d2afa31644312571595065c54544555f809e557abe1c5d70ba6161abe0c09b232d58860ba873b2c415efe0ba873b27ee124c1bb57bd8a4a476297fc09925fd023604685ff049d5a5eb1182c9221e5a5abd8d469086617ec3b757ab8c6a183cb7e47598bb21d6206ac0d500455e561ca9318af1b02c4054862ca5371a4cae49222924b057c94f95c712494a4e0ef929a800f12ec9d486eb05b90006000800702610f9694983e4af0316b42d5805300455dc6397876a8b07146431a8582aedb1e9c30593b2aa6f48b407380e5007a009c03b80612a6e028aa0fc525283d5dae2d685930e1a4554bbc85fd0b0d5d96182975da81e5522ba8c02900c12be62d79750802b005457c4103802a040ababc0152f295a6600a9698aeab0054bdf4733802a1ccab98c0152f55) (q (ReplayFast.packedGroup 6 0xbf41af500d844a4032c4bce692c1d5ebe17186cead8f443c1ae547783fe07f42b994769f3f3e7c12c8faaac2715cc2be86caa64f08246c44da58bfa09325dccda517722ea41c58bcaa53b09647d0501f807a00ec80f4f3385865c5a6d3d3a92e2d26961e889a49b2f584c57f42a38cfe628c15186e90f8209546cb81ff0b361c526cbc6e9069e1c72151c0f904aa0a8c0ff859b0cfe628c38d82ab06a934bec568463b1623eda151d7af06160bf412a912b31460d4c19b8f330cfe03f43e0846b08d2118c38a878f0dca0a8c07f981b04324a741ba8d9711fe297c57998ad2d8e0f044438873312e14240d18da71a5e38549938bd0b12f625c4a686111c414a7612a914b287e4a1c1bb9783313205d494e57af9e6619fcc51846b08d20aac12a871b23ae1b14b5a921d29f25e0c83a4f338cfe03f412a98a30f8211a423197af315662bcc5086e70b363ccc38e57af81fe0aac15180fd04aa628c235846908c6452ca1f937b2f5e0c2cb3998a12b3a0974c2f57af8e360c3c36296b52ce64a1c49f97a12f5d62863e087150f366282c38c3b506da61c2c50c7c10e2a5e74c504f9d8de605547ce4fa3a35a562a7cec33305fa01e27c8cfd71e8e08947ce4f3984ba09647d18f39044a3e42c58c43b213d3e8e12e82591f4562be1fc83fb295315cca5458ada0463ddc11290aca07b62b412e8257207962b6840825b206d62aec2f904504b65672c54c5452ee21532c53c1ff03fa15d40088430b14b617cace825d132d628e23584692d8962863c78f18b13f01e4bc593a8b13b295c52e989b868e29bac4ccdfb1c022f3429498979bf64c646de4bb986fa0e5c5dc5895aa2a29426d2c39507420e246d2589180a64d8a6cbd8911b8a0e2c6cb58938f761daac48c39706fa36a2c47c38f07360e745e5588d8c3218748cf986682af1b9c0ab55b794d656dc533588bb07a0cd2aadd55b27b9622625987a0aad318042c34d8d81120942246d569091a3632c43c7390e6a5f0ac42c5910c4d620e7849198b10316548bf587f946a04a4548587da2da037ac3dc7970f121c6276aced522bd615e2d597869d630ed43d08eb130ad61e63cd81cf098161ce3c79872b0ef5c6c38a5875a2d61892c39c601307961c60e981192b3561be797921ea0d741ac59e4281850245628f8cf2523e14b1e3e292c6b0db04d41ff586b803a0362c34d385042d087e769821e8a07140c49f5867b07a1e82c32d1bd1c65196e32d8022b0c71ee4787558583fa07fc0079584b0c33b4c10e585f9f7e61767e384091e81616e19287a0b0b30c8c0e94007834a001ac2bc7350b0d615643686ef0b0d03860d880e0b0a7160412858518aba0f9ac27c3ef0b71613601a9590b097116c93a49538dfe254ac24cf2f308f046c90f58458dfa3ec29e7c611279d610e7368e750a52300a606cc150a423032c20c4a7094a4342c1fcaf907f93fee8018f4f08123feac1ec6f10dda161ac1dc5fb0f4160e62ba9146b06f1c2438787a0b06b17d42c34481890215d48bf583387422c12c18d19f303558968189624b05f2f1c1c48da0b047608c3818701215d60b622591acb0574294202909caa835504099559da1a656747c158299c1e59b45e858278f825fe4b8d8716b04b027c04e89d6932f265c84e5823a1061bf483f5821a2d645dc315581fb0361e3c4b955578b32555aac2c573043953062da94c093c32784ac2581daf361892b03c20704f61a64194916b0b0d01fe03f96069e631bcc0aa8f3127c5606e36298138f721daac07c21d26c6443c0e9580b8f1e1e1438b5783b0165e0c5dd580b872e0e545ee57fb832e06440e957afaf5e0e5c1ca8c0493c30e5c4f057af9bc20e845e0558593aa0e84505469fab0a0e541cb8b78848f1a7c090824685af0b5c2c3579bae363afabc9c7611e495e167928586af070e846e257798026566abb5cf31016d5d9e04180b6aebb544c38d85972e3503d608a802281d703d407581d2aea7270c4da81291359048e0e381cd02455d3eaa482db029a176ab94c08b03a559e604780228fef090c3004009805620443fb8008aca704640ab564bacf22d6a2edc969066616a42ed563f85c60b72b1cc62d09795766bc984d8ab6f132c52f559b8d320b7221ac4fd086955e6336962e886b17ec21a44fb89f6553aaafd63f0791551eaa392e2aab71ccc28241778e5e05da287c5290a1e2f52aa5c16d0045551e19f82092c955516a8b9694aa4f109439b97af08ad25b6164896ca5ab4ecc96a929eaa3b1ef429d8566aa3312cc27684ef28671e8409a9560a7a71aa429787568e871e943bd87430e094f1e9039389a4e60a5a9c3c44b24e94e16026804903a54e0e152835ca22f163488b5371a226124a9abc03128850b1617782c4a68700740a052c78dd25762930c0c30c6a4d5a711c1e5250d335e7118ce119ae182c6724e23ab6e37f43088e228a0710c421785fb0a05494e373871ca457103c2604135826a557a8f7c1352705473e09a97faa37f04d4bb54af9826a2be233bc1350ced3c8609a8f20a2d704d48b544f7826a13da8c4c13527a545de09a92c6989704d46254eff826a3bfa432c13510c9193609a864c976b04d45da5155826a5e0a8a6c1352a95451609a974e9e6304d4b294f2f826a5e12792c1352ef13c6609a9752843f04d410f4f13826a5ca2787c1352a4d) (ReplayFast.packedGroup 6 0x39ba6adc581085913ee27d98f698db43f434a8c47823a0464c5982da8b932b0c2e48c3f0b8a356a2e4c5c9188d30a66148c6cb2bf17dc219595d86762b6acadc34506762b2238bc7b90e2d6566018925732af4b2c2cd871ab2ab0d1457a42a98f7e0aa2c1dd62d1e4917de2fb983aa33346643df875b1e11654e24586deb2a313ac248594f83c64a1aca6d81715656276c5a989cb297618c1aa59498eba4a8aca3cf0f30c135561d083951aa965162fe85f9306d650e1a283e6b2830d0c55654a3876e1ba48b551558ae6528a331c66322a964fe87c8faca02f423420290849f273e4c02290169bdb149c5ee4999b24626625f4c5c917d237b2633cbe918cd64f63be9320b2775c6ca834cc3b24662125c0cb81198551f6225947d2b1164e63e18714b26f1ee43b65867876e619ac9ac33f15b9141649f85050a9164ceaeb97168cb75ee4a7b450582de1414047865ab2631884a28592facaa10c42178737306d64b63e18472b25740c4b4d5929a06245dac93d21f22d9649629f81a289df13bc24a540d86da503417055ed847e57b2c6cd8d914a56486c90990a983729b460d8b5ab24715ec2ba85deb2436144774967f067e131456958d9b1b229eab86d70d16a9647e291852117b94a8e3c787850e2900260bf800893df4a8c4f747938afa1e4ac8eca5b070229c2c85ca6531ea0f9ac82d90514c161de8758472a8a31ee4c3b4c05976230141c08bc0982307040cd4b75b01a30442e48b748d971b2ca28990a98db31b46ff85c51bf9641ec6a8a5e97d3171c2e18c6897cf2f9c2e28be8b207165c3b0916b0c4d623e2948b5c9c6b38dc63b85c51c69106e2b9841aabdb084c2c35231b07a4c3a425c5811095246e00992308fbb1eacaf6442192361f74210584d85920dd2bf7c1bd03354bfe1ca92feac7b0bb4bf752ed8e564bb2005c4050015568eb1e95a29727149cc814b7d97262df266ad88f19a92e4e1c78b92ac4b0a8cb12576d8a325db2959c7b525655c8eb9297229d2300dc74847358e6a641a038c26f00e15ffe137984c890309bc24055278c8e549aaabc2712aad5fae1a897fe81d30c04bf5404f809e03a2769c2071da55d8e2da87a0a2f745ec032417b8f4e05ea40ec39f1039002e2c6800aaba70e5cbb155bd8c6a574a958c7ad256153461ca94d0906f20dc9d44f138de656f22f7c5ef1e25646e1ae9219006248ecb6398a0b23314ac6074bffa792640c5ff4cd388d6334aad2d5a514a50b5e0b682d68fe361043f84d919b22361c1a18dde86af13441ab59179ba214a45de5915a21e0cc26cbcd9714d559c6b388bc8b22715ec00b821ab2230d2c55454db86962cca6a8cde1073e2f023d7c7af1be1352e57e8adf15fe2a5ca6d8af69a2b345469c8d511aa6536c6a5590f880e4212c86cf2f097d642e37584ba9d9b3b3457f4341991e0d0463242d785ae0de2c84c11d03a55076a8a941cb20f0b441ba580196422b8c593887b1481040e2e887c102066002c82caf5067e2b32bd0d7a1163563d619f8ad0aef31a1c4d256e9aef2080a62acc552dd15076c7a8af098bf317ca0e8d53070a367aa0ed41d0722350a62fcbc5283a2eca62acc5507320dfc62f56e996f25ba45b359038a5a14c47375901859e0dcac7fc7712ee21512b51c7a50d561c1216bc24305ae0dda4d0c9a11a7123c6b5188f0b1fb18b425f58fb8c7e55a2c7cc4d107cd4be697c989284a702241294d5d972e351c1cc8d5cb1ef046c8c458f586fe6252c79c5250a4e2f2a1dfc7a9077e1582c78d6b51e8563be292851f1bc163b6292851f1ca163ae3738edc81f75e2c2d5911307f103b607d80ed03a5637e05290fab0ab61543d058dba6ce3412234ccaf08d23292b0cd8df14f53356c6d961919a963a63dd876eabd357a466754a9843252a410b5877ae3661dc3ad87a0b1cf022c21740aba70a086a052c0a50156008a672cce514f563969d48a84b1c73bf412858d9867e29dab1bca832c6e2a22689c1d907912e2e792937696f70d141a58ac288d72e2c1cc8d1288d30e645bd42a38cfe0a8a155c73131250aa639787a085471a04235846905560aa41518a8524a66362542ca8515116386547852514fd25ce4b9981eb1bf2a3c1c08a78abd357a468658dd826e04e40114ce5951e0e645194a85950a132c53e4b8199ca0e645c058db87260e445c642ab85520a8c2358a89066e0aac15482a314f61edc8be81e1111e23ac2b08a7f0a3e2a0a7a9c22704463d4ac6cc2a308d649e2ad2ca8d069629ea93cd5a5151925ce93c86e512e5635e10382191da709ec76957f3afe601e2c6acaf306962c52c69d0a51ee25c26112901cac77406c1128f6ca7cb58ecb844b6fa7ca2dbac68c1c5011e443a5cad88f172a0e5c5d258cfa6c6312ac66c3891729632e1be8395175962e629298b8b193124c8b64b9386fa0e545c958c786f205b4acd8374b18b12549ef5447818a511ac61c52917a16306552820915ad04f6734813cb17f082495351c58a4614845bc4be397c638f4719851717c92f8e8e28be2b17b1ec4b6858bb9e4a1b2ac5cc53116e562de8b9854a854719e4151532798da4c9c6955155a2aa5e1c2c358b5b16a0d141a48b02b16b62d4561584f8dde613ac5ac34b156162ce1da81d2a26b00543b5450fa26a143cb368bdcb163166cbfc81feb1471e1cc50c333066a))) (q (ReplayFast.packedGroup 6 0x3aa4a21953b060a003c00997e3290e12548af97b9251a2bac1c598ac9d531c6c35ac6c50c5112d61e38ba714b216ec35a8b5516b218347548b3b2d8e588c58884c7168a197448f88912b625f8c8e3976115fe59fc1cb92d322264ea48af82c303aa5aec10884b502d65a528e3c60d0cba24544888a4b238e0e8429784a70ead56c62dd8b3b14b204948e38139224d471e306865d123a200c40d8a4b074214bc8e395b105762722b11d6c716763aa435a8b5916aa16ec1e38a592dba5d8457f967f2c462bacbb08aff2dae2d52b6ec60d14960e8485356d7964214acb6b5623b10e588ab6bc39704c266744a056c78d6a18a2ad8caff2d6664f4b5b4ea98d6a2d645aa860d0c52423a35aca592a0e1b9c5a286b516221aee2638b3a8d6b2964a8386e90dca1b8cb6e83c70bae5f0c35a967f15fe5ff478d82b1037e60c42fa9265052d1ad652c95070dc6175c37386c516761ad4722921f0026080235ac6c5244a22022b4c6bb0ad21ad21e3c3c72fe931167548002878f29645358a6d188a1c6c35186c51dd229c4373860d0e3a1f145328a5d0a420f1c1cb96d6988b29b452c8c453326541a622c5bb14d62964ad8865d123a247c475889114e24ed41e38a312ec2297252cd9992bf22964ccc96c7313a61141508c45069265041618e94988b49c462282c306796116ccc96c7158629bc19d8adb14b262741508f32ad8f2964ccc96c708b6658cc2284d303fa47b40ff80110aea166421895cd16356116ccc8a5905465b1c22d99630cfe2724590809d23da4df47dad8451f69658e59281fd23da07fc00885750b32658a52cd9992bf2666452c99b5957e2b0c2698ab894b32964ccc95aea4030a7c22e82c308012966ccc8a5924020d2419d8adb16ae6274cda949d33720d24527839b139a469c2919942b36b666452c920106922d5c19d8adb313a66d4cdcc29f1e6566de0d5941eb36b0d245af839d139a4e9cca1520194b26664b6381fd23da4df40ff8145002215d42cc99b7336a480422e996316494806900949d056d4806527920107363eaacdbc5990b8a43947d8825d304566d60ff8599333266ce5af860d211d66c626983e6b35f0fac23959ad8d12621252cd9992fe90cf6537833d14b131166228ac2b357092415659a98a422992b26c28f2c990f661ec865cb2b7117415b4aadb2b62ac419f8aacb34f032c9d259a58dce5c52cd1d38525dd35fe97780191afd453e885914f00c966868be999f911a667648c998eb3231c343839990b3334df4ccc599b85760ab2cccc1450e35665e52f8b1506922acaae9d159221612ec25e85b5229d52dea5b9376a63b45f498e95d2b32b3b74cc9c6e71dd1664675f8f252fc15b1e9be96c6b31f183432e598d8586085c901821902a65e1acc5cf6d08164232cc4ca53151a0d2453a59878b56177acc2ca53067629dacc1cad90c1a2b7293fc0cb24fd660608e8378b2ff1b9cc90597d82320b7acaec67f056d646e22598e4993756c464d53f7a7ee0694bdc56c7828a5a5e38d96c4aa970d24cae527d8cfe1c6a6ddc385073e36ea740d27d0345263695580fd2a960d744c682ad077247dc17e96b90aea44ac76780312a3e486448d82b72476646cb63927308b611947ce94df265e452c8b282512f725a5c2a481ef1d01552e4c691f705fa44ac767834f30e6552c955997b88ce65e623282b6b0e703c4016554baa3e47dc01891272546606c93396b90aea4aac07e92a32bb60ab41dc921912360adc939979d08b60a5c21882512f720ddc0dd94f31d0324fcaa5498d9d9e65f407e898c855f05fc1574de9ad860f246f48e809a87350c1c08d7aaa9761945da916c9b4761cc6d1838d1be14916b41954b06e535464cf8d511a99436ecbc8dc5073e2eea4c6c269006248ec0338043008226341ae835f1f3a0bf499782b532f601ba4c6c03100ce010402180472476246c03782691d9e547c19b80651272576c951829721b60ad43409245131a1d6422d84651e1e1b8c18481f931f661bc20b916d291b1044c3298513006398a157c02b29190ab615682a3055d65f61db835d01fa1e6c1dc806f131a0ad2cbdc4652e2d52f649f91b49f87127485d843b1f85369e6d3835c803f1b14951981a8037007c252801a803f007c80054559c0236f41cc8bcc9b83370c2e28dc0980b515460294bd1bc165e61c9839117b965de707894d1b7d367e6cf83871bd55156a2a8c04a62749cc9d252dd898a2d2a6c7c02f032a063c8f74d358dce40c43dc97230f4110466458d8f1a6a10447264cfd9baa349c6f293131b4533ee57d8b0309920f9a664ccc9129a33ea679ccfd19e6332496e8cfab2eb15ec91793a4b2e704a452049ab935635245cc83991ad164c630d9930b213126c7e14dd1893642824d5c9ab1ba20e7c5de49ab872226aa8dad1bd1641398e73791b51cc561ce9cd8bc884cb027c13257ef838a5fba016c02d243202dac17c79730e54536561994114ad334616f962d2299046608c990897132e24c178cd0b2e30a8cc948628b2df19042dc596d9cd20502743c7c31d0d65ae2638a66b2d30d7c1aa87c332cf1ba438a4c6798ce29aacb2ca5906722972633d96514612fa65f48c6699c3307c67185c519c1659652b8a5b2b8229c2cb1c4312b995c367c7900508763ff2b85d70d2e156556caa8ab4b2c317dc21658b38c16) (q (ReplayFast.packedGroup 6 0x6a081c2d10f8229645d3927d0d7e1b1ca218ea90c7e003c081951323f61b9cca38ee9096b58ec84641038f821c1c081916b272e3e7a1e3c71b05c319fc168ca59078e12d435a82d105c217ecb6297172b5e166c182805f082a56c449583ef01be134c90094c33335480636096f1293a161c15889cd149e251c29191a707122bba2fdd20105c20b4425a8a5923f61b1475483050bf627b4374805f05825904c2881c5037a5f440cd97cc8bf70b847548a590d8a48042fd94f92ec25ad415b45fb974e12d435a82d1192e47ec1709443001e4c7452c8ea90d8a48042fd86e70e3a1f14c8584d1243a613cc588f9d2aae52f415b96b5287517ee25a86b505c229643629921057617ea98ed947251a1f1498e57d1872e0df45784f479e8e089c7eb5201aa760b86168871b05c260041708a592fa20c4416482d10e361ad41e383272d8a5c5cb879243082a49dc920920108e54906b5f834b248223fc59f57d185c20b4438d8a593306444c18193d7065e0cb420a8787037a013c8cd995a85c30b4438d86b5078e296449599bb05c2666418899af30fa5f44a2696952a2e555c7ac59af8e365bc4b629717335e1052cccc2d1078e0b8435a871b337624ac52c80370402450cccc999bafa23d62cccc5770e361dc41e794df2daa06f4bf6c4bf2e2d0b861e386b505a21c6ccdd892b14b2442ccc18311082a4f5cae9944d05c206bccc942e1a2160b84be897ecb3270f3c0dd920eb3070b4438d8a59060656c20d7c28b035d5fb6872959d1629498e565834316290f6e3d08af90de90b86b9a926322850b4635a8a5905a21e4c1708593249e17742d48305065e0f6c49557d18c1a660a1edd7170912615c0de83ce85c36204be882d10f261ad452c9993224e1654bed80130bba0c442d483db1c4607940cd82e1038a0cca1edc3c70d6a0f6cbe882d114b2449c00899930d1216ec25a97ed04a2093c18b88b5053e6662cc1d98306862d7acccd9bb2792666c3079998b3772d6c1a18ad8b3373b844e68343136d5fb616897d10b2a17742d585a914b25f6c188912700261e4cb8b993322265fb2cc9d801125561d6c1e832eb003444cb8b57d185a22d1e2ca924e85a3620416845fb81be13145a342d18d6a449c008859514b212d45d385fb05a21c1c35f83052a7252f49038b0d272e62c4be182510b565ee4aeb835701be6482a5ed99b05610b462fd912700265f6c2ca8ba714b2543cc3d8311161a0b443e282bb0e323c3c158971b04922192168c5fb30f62c3415682b70d6a5f6c52c8311224e004425a82d132460944164931c85a30f6cbed8a590622449c00896c72d6a068ca1d97c305a20942a1dc22f0bfe092449f9800961b3e743e282bb233650ec15845fb87b6449c0078a592d8e2e9c2d6926525de0a4c58698b100be3ae42fd87370a8652f2586c3db2fb649943748a592d8e12d4a8787192c821f1415b96b503462c345dc88fe961b2c341f397cda7924c6298ed21d09a2642a7aed62b22750f6ecd68a590b225f4435a8ba730ea174ca87987b303a449cbed801306220f6c314987b2a1e3afcc31997e87b717d43e2919b29460f6c4324b47948e27145a393091695365606193b88d6b365435a8ea98b3645fa35ad00b247e365475484b514b21ad4cc58b132d8a1a8c3628b0b162e0d5c98e86e72f9a2bca35acd9514b23aa425a8597082a1ad4b8b94c307de0fac3608f5d0b0d3656754871b2d8a3aa425a999320161c6c20a971707d63652cd3c2252031664e38d96c5247e166438d84150c52189cb8b83eb1ebb56bc30185f308e65bc4b5f81e1129a5bdc2848635327e2c62754cea93102402a754cf5d0b262e9c52c98750d125c1475482f8b0eb164c383870d0d8a61d27aed12700226204cd38f9f0b7612d47ae868904a2664c3b888b50a122534b5f500b9f623eb27aecf5d224e0044c4099a71f3e593400985bb174e402c15b87c530fa1c64373986ea0172964b638f5d096a5ad40d1900b279261047f859a794b21654cd397d18bc6648cc9d97d0b34f66b42ca8ba72a1e61ec2e9981d0bea66eccd387c50576466c15881bf2749669e15699a7056d66ee93298630c5166e658999b38b8a2c52cd0c35701bd667659199998c1a2c9acc9d5af33262d04cd083e6b327134ccd95963af864e5e2fc85fd1d7140f69b8944ca0774ea48a7500b96820f9ccd08b3c9ebb2e9c52c9963006e08048a185751f623eb47ae8081228e4a049cb813703263bf4b8b815300453d76bed80372286402c1e3903d1eb9402e83a8259211d3d7681d8f5d044a402a81eca592fb60c0ccb195b09f6341d412e908e9f2b3ec479e82251f293e7e81e8f9f1f65658ebed953b0e354e5eb07912d022604440759396ab7356e46e65941838e0a5ac22cb230c1a3922b63d5070f721b14a744f9d856e5b1c15644b59f3a12d41e38a59308a2d5c1a18ad73282017cb8b594196aa171438090d4b08b3e7425a83c716aa2d5cb6ec5c521195b5e2538b3aad8f03bc14b5623a2be5c5aad8d6c52e2e10548af910aa38f0d0c56b4f9d896a165492783c714b2471c5ab834315ae3e74b8b51c7a38e2d54847860f1641471e25a99ac9d531d6c3b098552e2d12d652c84b50e361b145ac8b3b1d522c442638b450dce1c743e28aff072e59ca754ca59096a1c6c3628b5916aa183459d86bf078e) (ReplayFast.packedGroup 6 0x320cac9963126193cce33f8f3308ca5064232805f054e0a744959907058656faa0cd98b096a297a799d41900be0a9c14e8f331255506633f84b52fe94ef605880a9261d421e8458437210d4e6e847908b087a3eb29cbd91d14b94ce6a9c8da2a63b02d4ae6531bb0ae161cb98990ca60b026cc5e527d94ca5c841f352419e5e123a244cf25091148064dd834b139941fea6d8af698eb31d405a500b8486161a798d90f1ed90cf619e914c9d5304dc3b94c75810609143004c3f806a495a52cca5918c230fc1a38c748a8f151c5854da3955a6594a0c4d9589a62afa07dd515312a2c141bf8af080fb4e6c6d1405f80fa017c07d87c31d524902586c037228503ee83f8f3080bf2e9c6ca8b0d01f6017c03e9201056e402c3e18e8723f61c7423098d90dce3c6480b8a7ca0173654798c05f2c29343e2e38d0e9b2b01f42339733161b01f407d84650546017c0969201161a3a1cc6c8f6c961b017c03e84652c2903ee03e8b0d0f86017c83f92010cfe648c15b8f3108c2599407c8d952016636407d93a92c3629f2805d5cd14fd36563e18ba7229610c42168f9d002e13c4ca34c23984636546134b0da0fe4eaa02fcb0d00fa017c3e1900b24831c6c41e8679056e59943b38628a01701f45868ea98b2219cc41e82b708ce648c3134b0d80be01f43e18b0d0e3a1b9c372871b1d0e41fc7549443107a003c1ff98a5243a402a893cb05326a29c2586d20120fe01f402f87c3028a620489397db0b2a5b1c00895790cfe0adcc9185df03d65994b8d85ad161a094494398b6a40320f403e507f80fa20f4cbd4ed59daa027c04e89da9dab2f8404c8a1698d34dcc3144c6586862b3250cca5f0d3f037c26a8a6e849b12dcc23405f80fa017c151883d049a1184233869f26e618a450c892b18365c7cc8389e70c1e567250cc07d054618a4233908f3316335a34fc05f00fa20f423384610d3e24acc8389e7275256fa4f3d78b14311a7e02f807d107a0ab406581eb0d3e119c230824d05462e9c4f386291e3e1ef42b3875f2936450c2cc800f006e07fc90389d130420c44194986093cf01f441e8f9f22965734cc58c291b7a2f341ca907e8d3f03e402f424d80be01f415184670bc5017e03e805f107a2e9c15b82ad0f8e119432293eb0cf219fc29e824d0d3e24acb3791591daa462234fcf9f29ee5734cc58b06849b017c03e883d056e1f1c5d382ad0c8a4fac29e90ed2312119401a97ff24e659bcae9829680bf01f4126883d0d3e017c05c900b313a24acbd380372a4a537c896991493c3444cb37405f80fa20f415b824d266e119405c805f20166274495990706225f14adf405f80fa20f49be900b1256641c02f95be849b093434fc07d107a5532126cc6500fa20f415b845f2482093434f982318d2279c63e8c9d26363212126c07d107a0adc63280b908be1194900824d12566354b8f952513c14906a9d920198ca01f441e82b708ca02e49209201049a627449598d506220b245dc9672849b01f441e824ca48301f441e82b718ca119434f9673320e41d2900c07d107a0adc63280b908be11949be8305049a24acb8f98d513c3457cb3998af13c20274c2f424d855a3e7ccc5828b0499319603e883d32b9314e6298c650672310a7bcc40b1ef13ec631a941e9f3708441564f5387e2014a798d87b0b2658ba52ccb7b1b860d246a349758f423c2432849478c9e43ac06b974c80fb25d403e8a591ea63cc438d86c52e2a58dc52982ad00be0c1420a98d907de442cbfc9701128e58627a9c97500fa3cc43e299a50e3936563058c2099e713ec0e9497580fa58dcbed8d9500fa2e9c2dd8a591e62174cb8a840d207601949d481bd039a25d415b82ad31b211746798f531f2b3fbc25390909ea75fe49cb93a49e6301f4afc4d9580fa3654afc4eb1951a0d0c53b4d958bb258da631cf090b0d2f8ec1e83329433444c1fc956f0b660cca4e8d4ff26060a5a363c09f013a27422fdc32f009e0cb2282c64f05a10b8637383fe85a3035c14b4103a672161a03ec1032d8a296403e81af174e0b8408182d1054610546ca92770cf2442c901805f22be577c15083030a0a4904bfa4505abbe017c7cf803501723cc40cb87712d7e5f4483a407d820601f4b62424daf065c0203ec07d05c2040c16882a3049a49c4759947f013a0f1e7ca8c63044e08847cd424d85a20b8422d86810cde19e420a807d174e040c1518a5922260fbc1f8824d2fea3e7c49585fb12563bb48cd81d5037e1b1c01b912d040244bc2ba98fd08621e3ca6f8505078d1b1e35a8311096651348b996948bf7166ca9d8f253176161c49e80df09665f8c79c8f532149093608197f505a20b8420a945f07de444c22d86810cf201f40818a59049a3bb44958fb11f29093633c82a3049a24acae68f9514320264520424d8d0219bc33c8ba705460a84a1f824d116a466c2a681d5127e4b6458d8be3078e61044408ff1022e46221e3c5fb16490936a1f86810cde166c18283c71d6101f61688035054619bc34097ff017202dc776807d0d8d06be14581af055a25b4126991304953656c2584148d8f0a5c15646b5b0fa24aa2fdc5fb06862b5c4db8acf15ba365451c45fb94d626bc5188a71277a298a1e3d43f260a0ab2081c2d114b2040c1e386c50d8e0804a9d801305c2544c37386e9290e6484bb080df0a9a)))) (q (q (ReplayFast.packedGroup 6 0x274208ec2dd05b604749074d3996fa34e4c668ca4a9771ef429d94bab2ff02646535891813a274aa8dc3eb21d5313687990fb31220682376c57d0dda58aa168d51b189a193ccbf82d08ee7081c13d8772b2ff005c10e59118a1a2d4a740c1e51d015c063c397009bbf103422b4daf9b5e300c6ef8e6d296238da693d9111a4d51862939460acc708ecae44eeb9dd6598acb5c2dd05ae0b6acb2c41508b21002caed47301365a22cadd273056964d63d686589d4300dc7504ec987de12ea6e4cec91585353e5ae8a4d07322c025decdc9177935066a78d411795648631a86371539023e0b3808eb23b5f044474de7802210ca5f5cbeb147d353e28d85311bcd350628c8bc2973b35045ce8d4eb22f004ca75d4e50afa53aac89cd29268a375ac87c3b505b164360f3819ab1e738442e28e12aeaf52d4bab584389922712b47d85700ca5da274acaa52d1e2aa240bce95176e205c5d9404b809603628a2c75b0ec24512b79c00f24ad5a7609c862d31114716b799402988b31140304e858efa4aba6ddd1c516dd36b60f2810a976f36ec60a8387176d2ece5d983852d393036c218c0d0a4614bc7424bad9b5a2eb2c67c139319d6366247916cb0d71eb432f569b8022080ab47c4cd154137466e890a8ace342a437e90a48287472c750986b0285268e79789a284a7079c0d0920d04a53aa6c4497989a93212c8aa85972f465a6c22b4d47815202c40114d3b840e09ec7544d159a2a35225cbcd3b1a8e0dfc5cb5657b1e6645aa92cd4d1b3a0e145e051fdaa4a47f40888334a807071c0df819a9b53114c20a4371863e0c841b8954f03a52f76a018da92d1e2f726d4c39f070a36a29bac7ad0b8a4dd43824ec9acae59c24d0ce25073e2f6a4bfc97f06f60e4c57848f193423b243ce88f097d7292c2658a4693431e744d08ec8975b2fac1c38bac941b0dcc0e28a0cb1af2d7c2948a4e9b5b0e7c1c28dac9a9725346a540d581a20352c6ad16b2dfe1e825d5c37b175525ae3c4896ab1a30a941af58cb823221926decdbd07222f324b3c78712cd62ee9f6835cb16f0ecc14c983aa93f1d9ca4f4c338c6e18d46195095a2ce4252c58c637025d6266b8084beb12b0edc1488323311306540c781d2b0c301e4b999158a68700449a1473d8ebe1a6c39e49a3a46a13b4c4489a2b09f4564b37584d811e18b2c25cb0316be0e645275841b13e59bab3cc3ed08a6112cb3c5833af3e0ad2925cf0924951a7634e93c486e3074c1b8997c980330045e089db2a662fb2c12cb9b1ac2146c6b95819afe659babfcc50505695d169c482b493473cbc91244998932268a271d83d09c536e617f813e9b635d146f0837b1b61367e14b82b49a87350c6cf839306f636e295ed2bd2d852dbe5b78c8aaf071e1cbc157dd9a9a25346ba57d1a2b25c5a557caaf158a0e045584d439a86354aae4d5172d2a57224d1c9a321a157261ba83730d365722be5c5c50cb95f162e29190af4f1cd41b9920732814f1e39a82cf278d2ffe5ff97dcaf3f141423957838f1e1e5cc2a574d9e265c5ab99d6952a2e476a9aec3b126b934f604d80e290a318d44284b999ad22e641c68d3ca57b4af432e5731ad2a55cc8ed572daa2e152a5d9cc0f070e2ecab80c78f0f2e1e6cc2a4c47988e0b72af4c2a500dd55161a6898ca8ab141488590eaa7b35514a2652dba8aa626292ec34b149d33ce0aa86f319e64f7a8a0c739309905de10c8ed30e62081c13d8219042e61a47698017003205da7abcf83087a3d02757d0d524ba400a204cf852172102486a4d918bfa0dbc75788649a3b088c1138f568a0f1ccc2834c79a5b634745614c7798f2450463b43419b220d026ccd8cb1b322ef25b9c52f16e5418e83195e8a7731c043818fd8a0c7418c6f583a11789418e1cb8395181d41060ef93b8a0174f249ec8e429ff317ac2f490409fcf0ab433782969dd73bac17a82e91fcd3bae7fc82e720c5040e775900b020558ee2128544ac5f467c3b54a0da9b20dcc0e3978082073bac08140b3802602ca47bc8f71419555eb179557147958be1ca9832ac372cfc1f3834715715866c0c89b4ab7f1a54a9c55b79e82102c7e34eb19d62294a5c0d783170123dec1288f6a40348044d755b189aa2c92ac9c01901b20462170c6e505c1426e8c69086a12b113c0e95093a12a426c3a59092aadf1eacbe55557872e2942aa5cadf067e2b1a4f1d7b90a851b1e3638b6b0132278a7adcf8b04463d6aaa3c44b127d436e0cc930093f35a444fc89d49abb436c6ae553b84ba2e360bf8b8caa2b0734c68514d957e453457f54f994c22ad41a48b24a9b73edc81f825b214d52f69e295172e59510e907951731cd50ee7db90a7087a428aa0cc0372f3d3f9617682f71fc945361a38b56a10f421c8474f3383ae27226e7c1df03b626b219ec33d2a96453261bcb4b16b213345af4ad396324c3454d49e596362c842698b24896312c46e744c78cfe131c02f829d15a666344f2966e95a71f0464b91fb1e1e635a4f2c4c70cfe017c20a829d2405131e4f28f330f8219fc38e86e7192e47ec787805f054e0a74151990b186e119422f921d32d6131c4e28aa115f62b4caa38b2a986f0a9ccbf49e59e6619fc02f82a7053a12d433f998b13ca119452f49e58f8219fc38e86e7054656dc52e841508b6665453083dd14e2600c3d589e5186e) (q (ReplayFast.packedGroup 6 0x56ac938947f086a452c8174b8d84b63cfa21acfb91a5e24fc1478bb922e615221b6c2ad05461f341ae832306da074c21a8dee96d307ac5c687cb01de2da481894bb31ee61f25b4c0f908ce4e0c1518b6919ae297ccdc90d296d3119c1518ce12ce656dc12e900502fe2da48694ce188ce58525c6c46703d60d740778b8d20621ef4a5d98f7309d2e369c180f906ba0c4c233846105460bf470f8b8d00f262bcc2f8ffb2b3a10246708996971b4a54bc5904530be3fecace8409171a265a70fce1f19ae3fdc85690b11e5641829c1c2fd053660642339383308b5fccb8b5819854a0a6c17e981906b960b62ba8430a0cb1e1c8324d399a722afabf0cb83171233042e189648193078c0d08137027203229e7d82f06693bfebdc85489bdf153449f89e49b7f57e45c29714979336fc1ca8bd088d711ac6f883a11791260e4c195ba9b37183c6f74d3983c22ac2655d7ef1a723bfa652ccab194a329cc018cae9a735fbc77e4089863e02240e94baf8f2a61125d4c2a3279e0a8ccce4b858dce44ca5bfc46319d10df65c28b7f175e0df45df4b7f87120e546cd4b7d96fa2ea45bf8d38ae4f3f540bf900897332eb45cc568582fe3f2279dc20f20551bd679d80451ed11a5e25985b30d2e1bd24ccc5e332461644b7289992e3645dab33c79326ed278e99689e281930324c4455ff82d6059487b982d0b026312ad0c96308c60bdcb86554f92c65684b8654e18ef61c12941cd8d052d39c63c3962e9c3f32d45c08e1d8e621ef43b54e118e363b743694cd5afc21d7475c4bab9c2236fc7c394e0972f2e5c66a8391175536f624d8f7c9b0f387c2e28e1c89fb022c27e954e9a6f34dc1a2833b1b0d355e398981297b30fec94183f896eb36f46ab4b6996ea2da45ed85c517b131c66388e7131e55386b9c8e02a2af53848ab4b8d8e922e32a9dc5992e4d4e362c5858f21a932e6045843089fb13f42194b85998e2e141bf8cb8a05f3e44a6d4f879bea336c3078e109a3b34747c38221205d3a3e2b98e8ea08b41144cb52598a464962822d04504ae617a1b6c29330b50226044836d30a665f288ed701098542ae17790ae9a1f343c86a858f21a5343e2c5858d21ad2e565ca900499ab5a145dd4735a2921cd23c6c78d27192e5617b90d688d333545ca846899c31d24a9d4c1f983e3384aff8d0ea04313ccc734f73a1563dcc1129020996744747e3843b217d2dfe659838516fd2e866a98cab072a2e82806d2e1052e1414b33446388c6429a7afd00d1ebd5de67e3940da1a610f48664c158db64dd25d4cba91a7111ae2358397072a30526e0c70b0bc51cd639a8586984b2fa46e04c1f984a57fc60f42658c2209928e5c1052ef123d60e981192819195632a88f48277363c09d47db8fb6472c0c78134a2e745cc19097b8b31742a482e82ef1fe95686177968cab375aecacd8afea7db15ec10993ed04a25682c95d29d04ae0974826529da53a3f22808c4f9085d3ee66978f919e723ee412b8f909f73414480882251ec93cfe79f8fb8b21f413403a8fc890673e0c4198f7aaed73e0c7bd843b1e81001e9d480069aab02e40cb976a972b35545ca5635ac6a29dabcfc1dd1385566e0ef89baa6430e5c9905013b21e566a7efcfdf05de404a7eec2ed05ee3f72a61c4650c510be617c9520a84b106c10e51998cf23e5e13b862885f319e417c827706a60ada79fcf3f044a3e5a059c0b32c1d0be617c82772a990be68cc992b0ece473413b867905620ecc17c835b0b2e11cca7f9903064a141217cd19932561d9c8e682770cf20be42cb82b1069a1b04a619425306a5e7aa61c2770835466613b8679298664aa17cc3b323320be2cc1c3d121653f06a428a3c9cab153c2a985551ca936ee0e695b281c303847e04b739b762dcc64c464d802a5c6c32659818d7e5f0aca9c7a50e9d653e10a93e2aec743ec25f5601a2b258026bdc2190b6247a4bb14d6587022baa6b0cd611aea35ec2958d649ac3653c6b085211ad1653e28f85251aed5e6e30d979aacff59fc57f592b8cf20f6a091c29702464e22baec6732eb95c66a01808e876f0edcb8c5757a8ca5d5aa5ed14b2979510e8a59442a81b0224a0658f1854664aab2ec16b2cb951f6207947cac7b0964b1e52a98f664aa2764c6ef1d911cf62f8873cb19b1f0c92942a987660aa2bb7c7ab2edd623613c94ceb09b02bcca757b1829e654a21ac08b08695d3e284893e90031ecc400572b8d2a5d3ab74c0af31e112362bb848ca543075c95043e587a20f92a08d4112dd15c663dd988cac53020cbd851358f7244d26c8d64d1b21409e166983d0666481cad04eaf9c8a3abc11190269f1b07140e6984c83071b540c281831f1958269ec85f52c113fb69b181a097530e6c5be838317510b6e16e998105b51b567f6907d03023eaa34ec1150daa1a7416c4d9983ce042a5c1cd991705486ea8a833087b709dc58683da85a353dc16849f1813627c24e8c5f52c524c8a1edc2770c520f6ca5d87bd08363c7cc6683b30b32486c9818013231261f21edc277335a2744a90841b1e3e18a42cc9719233e0adc1d987bf069a0f6a25cc4b903a536466c887a093a3548413b841b0c523c7c18885992436004c15b94ff2606106c31483b30f7e664c1e78865037e27441584359ae560d62c66c277056d0f6e20a847308a20fac1ed49d1ac0e) (ReplayFast.packedGroup 6 0x14c13b949d303e04e462985812daa063c9c5872d0af614fc2848245061e0c0cb0f8d370c02105c2148473053658ac49589e51102352c2084c538a7e014c13b981f26e6314c15195e51b3f131c0378d8f081e1e6cc994c5380a609dcc0f93732d8a314c07e840f1b3e61e46c74d9f80a609dcc0f93732e2d314e9b9805304ee5274c0f81992d8a063c09b81391b3e11cc20a967908960fb4011823d18a5367e0cc853f00a609dcc0f949d26e6117414d842d18a71054901971713ca444c49595cc861b5aec1e4405380a609e40298d9f0cfe02bc0588c53294a4dcc0cc96d91b5a4f2c2c9924f2cce0c34a4e8d9b88e603546cd53cb826e599a6cfc67f00a602bc62994a526e6367c6d6c7070f7211dc23997252dde1e826cfc67f00a602bc0588c53294a164c05486890bc658742ee924f18c650f42099541033e06fc0f28d9b84d6367a69bc78729d1314e8c580530cfe314c7dc8689231a19fc6298fb90f26014c057918b26e611cc20690eb056a1efc3b5878f3265314e029867f26e6366a029c59500a50b6e69b8c5280a719fc02980fd257209dc9e596cd00dd014e33f82db282e014a16dd5ff0cfe495c007801100260b6c6d694178b56449216dcc112fde649433f96671d121b7c16d4c118392304216dc67f2cce1c44a4e86bd0e0e068c3ae87630ece5fbcc9293730f42657c7849207002a4bbc2fc896905b652a26d6cdad0f72505c3c787970f361b94bcd876aa82f500cc9293730f721c6413b94172c3e604ccaf972508ae11b26d6d7ef324a19fc9b985dd0f2616a424a8dac80a757fcbf799250cfe4dcc0fb80532d2a0bf40e085dd0b5236b62619716838309dcb6340538cfe014c92785ad04ee60c2029c1a32fde500c33f937300a636b49b1810b2b160704ba2831104ee5e04c5d85dcaf035b3423b57458ec61d743628f090bb957fe33f928900da09dcaff96c70bc55c9e1349744ad9b5c94c0d55ff8cfe475c944806d2bfe09dc29f9373081a5b1c2ee87930b5264caaffc2770ee1318e3b1875d1e4a318aadcc29d25dd569e3d88704ab0f575cc6c5541838e0594bc054c78546531aa69d5cd13c9531e0cb8191239e131aa54cf3f2b9a4d6cc324e8f9d1e166cbc2549fa01a43aaa3fc7710ede3a3c2cd919ea86b401480084371ff94a0e9c482b0a43f03e40d142b3a40e0aca8d6d1ad01f206824b5c11101d5092e128824b0af617e41dc8ebe8f3f1e5c3cf896b32065b626e5d435121e5f7a3b6c53f0e5e1efc3b64ce9a9a64a8a4f8c9f119d1333e90f8498978b333c6e5809f1789440607e805e988f071c0b4928286e30dc46234ead8aee15cc75646658f76164c3ad86190cca5e4c6314eef838a07941d98eef033603c48e74eef838a07941d991011ddd50fe9ab805ea7db19c4c4241579e1e055a859c4bb30f213b43d04fbfab865dac20390b308763efa276c4ed31ed4f3e151806e88df1fbcbf1446d88de11b29c1c4190ff622c496453718d0e0414aa05339852a32fa998d6f7111e200c45c95a701c94406152912aa0c3418488083532fea119c52f52959462296c1c48a52a2030ecc01b81e9028203bc73450e1806e07a41d9996ca0c300dc0f483b301de39a40a083530d3d17be2f7981c9beb5e846fa502f865e1a542c349758bee25d27fbd8c924f93f4ecaa8a609f735c94c094f918bd608e2244ceb909113cfe99c989c9e5761ecb0e4eff9642078457a4b73a202422a2dec5bd0d652dbe5b98b6e9ce301bc02f4e1f82364cc26f7c53d27d511be151846e9b3703e423b4d8da6e24f62145c2ef2b0d06be14581af26f509c613892e92a7635ee15182d09a8319c46614ce180820362168c2f919c209dc1688679056e0d4ca4f91cc9a5f0fcc2604ce18cf211da64dd373298531a69b98476977b35045de42d184ee19e4168954d06a60f6a611c32504310b4623b8629083611c4aa6834d056252ec168953b28a92ee698090db27d52e0e05c8c6908ed2da6c848fca94335f84b39418783ae026c0c34541ab7218446cd437d9936308a1b6c36d03c60df407c958b250e5fbc0b38541069a0ab45c38a1920620bf49f68dbf16d206bc6c698a10aea39c25b4d58b16d22e0c4f24a1986da03e42a08a19170f118423382fd308115061b680f92b1605acbf7940303c60d741e68541143240c43b598f70f1e5fb25c1d92b08c52866ac594f3034515061b680f928060df40f1835d053e32ac1e6958b02d64a1c0d184670a8235ecb0a902f14310df617e836d015e0a941ae958b2fde500c0d1829b054607e4134837d206215045b493cf2406115c20a846c96d357fc8d6845d27ad10d646a891486fb0db4152835d2dd21184233984086db4e0c21a834d055a0bf45dc938306da40c421a80f901962da41a696b30ee2142415180ff19c22e0c697845d1bde118c5c3837d298e2e226f7d14b204261647ce4d2f854611b469796cd08c534be225966a97070d346708b8329b606bc03c947e99c3488c92a8731038a06bcc51876a97734e0c5b495f8886b0db43b88b6906ba1efcc54436d96d24e0c17e836d069a0a7ca5480f92bf25fd421a8ba9315a3e44046943f1dfe24fa21ad4a905462ea4c568f91287e5ee49ee8549086a5c9c5f34435a7ba15247e98f7304ba43821b6d38305fa2da4151835d0f9a0ab407c80ef01fe5b1422e836d00f2))) (q (ReplayFast.packedGroup 6 0x431c547853f2d294a4e01a8ef9214a5ffc825825921aa2174988906c90bb0bdc082868710b9448e17e91daa02310ec07c8fc69d2f3a5c8ac82dc92d709d405c4113822625aca5a4f3381f2601a697c199225a436a27dcba905464f420e4c1c909f512362c0848c8bf31ca49c7428f8bf20a3a47cc0d7293d09961d08264849b06f412647698f7a1da2190c7970641211688a943e809301244224411866e1042479c6ef1a5d0346068975882db05b4c8048d383b63cca045c08b202120ae1e999828dbb0a8ca9d44e59df6238c8d491e30a1a48f447489190f6650243f094ef2232181c31b86610b1624dc0f885a1107620ac0609293041e0ec42a788eb11f21b7445893472246234c27283d511e520060ef880098eb31d405c4de9a2fa37a2aabc593332135fe6bf913aa987164cb9543b5876a631a27dc1bb09f550761dd941c8cc761e43314ff18ce65a3a672c2a7316d09360e6824c9203555c6724625854654ec8a492550c49205613b94c28f070d3c16147698e5e1da2223c53d2f7d0ebe1d787a50db61e0a0c3c0c302be10640c388151162234c223877d12013ebe90997509c4b1eb43d38e248dab075c0ec89ba8307060c36a8faf02fe3fc2b79c75b0c995b56073922912495b361a982b4a017402c5ff545ba3f6325c30040f7a8b613ac2c08605092a03dc08d4b83806a03e413a9766835f09a40d740f381e62e0ab5dc5990c4d51d601e9475285137b66f685310a4a2f5a6f6cded1c415a161f997d2955f25fc557427b840e09eca328049009a5feab03d15f2c0e444a806d2e10a0a5d248065395907a11da1dcd275065d02ce13a80b303860c2413a83b9031a064c8e7805ea5070544196507b898e0ac2762cec50a4a64423c6d68506e51926324878ca0ef493c3449874a0af29c45af834315b93dae3e0871897234d4cb6c8ebe895f415c7b5901920f612bc83b43b987720ecc5c850939fce3bb42c2878925053f9e7f382b6a107424c841907d0e8e42029c7c163272920a61128829041d1c9e9b998da857f1c9c15f938ead0b0ed40dd81c702d23a828a2c5970cca451293dd27b2845288e511931914051a760b4869d06e559e686490d709424012147c28f2e2112e625c87a0ac5f53047ce4c23864a308c14f835c839f62640e798548d335a14802413db19e04f21b8c69906e1514664b9450ac470ebc1d58cb0823304641939729004557fe577834b15bd57b629582608ddb0b3437655e58b2a6052accc27d04351bc637286f106b5308e3c787871da6308a190c7870642404aa74c4192592468495854c78f8a0d44acc54a994822b8c1bf8af49a3f082468f53c38d8a4f0aa52d43d0c42186cc9d543d8d8a3ee4c0f54178d8a4be29e5c7b931fd4f0e9e18277003d4f0e13b8fb8a77b47ec64b99469167146c459536daf0612ea988c27505fa47b2956c309027d462e14d805ea1df05fc519509b84ee017a2f7c6730b2217bcc08505b8dd21c5a80ad6f325dd3fce2ca9986915316ac45442d583f207dc11e82d52bd92c3658683109fcb13aca7b4ef5afaa2632484ce231319028e03a91190fea2424a7780a3071a5f7a43fd1db00f120fe9c2977e8f371c941c6919c891750c41b1883f10fe0e9215ed95f003a46220b2cef50822059413b805326e60af405780b101523f94c75848b0ec64dfcb628ff30f2e1e6c7474ff380a663ac9bf848d26d9122e9a995fb31fa3fcc24589e526fe426a7f9c023008e0fc426384769fcb3fcc9b9827726a61e6c15e80af1fca531c2394fe59fe61e1c3cb8ef526e609dc9a997170d860af43c7971b08224654881819926b602bc048949d00a63f9413586009fcb614422590170a8e116c629970b00aa3f944e14ff380a64dcc76e97169fcb4ab4ae842bd882209dc0299373057a4d4c76e939b13c90af677a841102ca527402993730a121d7415e8edd0d861af464b98630dce1b94cb59851265a41d44a68abf30a20dec57542bd9dea1d8c29f841102ca09dc9b9971713ca573485e82bd26d93bd62088165293a09dc02993730ee2462c69b85090e2e5c5ccda96bf13ca366c77a95cd20ea4f0c1bd9355129a2baa77ac0b101520664c7e81a51b5b3bac6cfcfe520b63fca6cdd7c72e2d352e9a19246882310440b2949d1b45314e22584148f1b1cb49884697a77a43ec199441180a640540b28245a93a62720b2d49d04ee014c9b9981f0f1a0594b11892a82cb1e340298277303e4dccb11805304ee607c9b989e500a609dcc0f937302ca065620196c482cb314c12281950f1a0c443b1853f00a609dcc0f937308223a2400e816504ea5734ac596c532be246c34b8414882306541228509293a4dcc9ad997704ea09140ca878d03ee4d6c29f850900a609dcc0f949d26e65fbcae697172d7e105c9e190bd2ba612f44a6812307d61042629c19504ea30423c6c2450a7e5a5418282771a6e0654029981f26e65c5c25fc4bf060f5e34bf74245832a09d40d1419584ee52749b98139026e0654b6c878d048a02bc0548d3b0326063477a84c71b35091613b81950ee20c1c9a990fb0662014cc0f949d125609dc9cd937313c906560298277303e4dcc29f8c530b0206541518d9e832b04e409b824500464dcc0298277293a607c0ca96c518a6063c29f872d0aea15ec18782692c3e58bc30090ef085e1174c194245a6e6) (q (ReplayFast.packedGroup 6 0x217c4cbcfe3105e3fa242fc03505fa09bc8d8807f19e215d49119146905f1d242c785eb2fbe24141d3c83910b61a1c1d3465f86162e0c18482c700e2180c3b890070e9250d413a8cf08cb700d413a92c0890309bc2ff865b228d0b1e1848ff480e30c240388ff4841b26341b6806e80e3197c12a830b0612401c17e82e304ba2e9c0d78fe11f1e3fa4240988122fe1a1c13e90030aea15dc8a383612f7201c47a7820d105e217c163955d020212547ff48b381fa4862038c30901e201c40b48ef5032e473a32fc3090cbe09647fa465f86123f8a274cf7104b23d8214fc3b1288a463a0f4c39f146501e606282a5028a03bc062938f079a0db422e80fd053e0a940f482a30766105490181fd03fe003c2b9965b08020dc44628079293e0d6a267c16b033503161b684670546197c5aa80fd054a133c06287ad0cbe13a41b6845d08ce0a7c5358b21165e2a94c60860f2e8121a611795168cbf031426980de818b13a41b6845d08ce0a7c0f482a327a22c945548b3316ae2d6c537860f018a1ecc6c28adb12da0d341e78aef21ce2d7a27dc409122513a61b68467054a4f44afc44cf869a017a204d1a910d245c21ffd09107fb088c816436d89d2133c15d80ef21c20ffc32f829f06da03e407e82a507fa102453a43ff89f6197c14f84cf06da0d4419b80f9054a0514974937b2eb651dc0fe81ff002215d4459836d01f203f414f82a505462c4454c8b09162629f456587b3018a08246c283ff1e723d7c80748b38546155c21888b32e1a258c2538b0a916737f46f98d2b1b124c9c6fb80c5231e5a7c9f344fb94be418432f829f06da03e407e82a507fa3064204c14525d213ea1fec14503fa07fc007857307fa265c20482f71ff5197e152911489f74dec0fe81ff300a62aa274d3d1099f0db407c80fd27562e34a70865f11662d945b584e9099e2c94307865d09f62dc459944fb9e8a3d8c82244cfa9c20db45c6865f11662d945b584e90c6e0a7c9888917123a244c43588b9235245c427d8b1915a62b34267934107ba2c74117823127be572457144fb96ca53841b693ab171a197c4598b6b09d218dc98889132352245c435917101fa03e448e88b90f960a94151860f16da18a427d904516ee2dc45678b35262a2adc1ce90ac96e3247445c8b7096ef027c5218b71880e4c325b6d4e116d6183c4598b6506da2e3427486372622244c8d4891d115e22e45b6809f252e037a5b6d37314864d149a39341082e2924118853b25b228ea274c29f15522a7407c829f256224744578a9b0c1e13a451a809f252e2a7a274d373155613a49c08aa296d70a94b0a4b65854a294c14f836d29c230cc459865f171a1f2c07c8b772d9624744898915117246a44888c2918562db49a08b6504622daca1f8c5696db1f2c5b69373287e321c8738c5896cb4d049a3822f04622dc45b296c118b52dc63e580f9287e545c5b84c2b8f960a7c5b08c3126e650fc61d8c2b071657b461a4c298cbe538414f836d18662e344598b772d9624744578c291862183c04f9297186930a6530865f29c20a7c1b68c33171a22cc5bb96cb123a22bc45c80f901fa4eac307809f252e3204c2e930c96ef03e414f8c3918fa31743078b770cba027c48e88af252e323a459c65f29c22e3407c836d053e0a941518c1f1852171c2e1860f190a30e462e88b3301931763e59373287e32748738c5c916730a460f809f11663254639934110ae22bc94b8c7098e708bc118951718b9197e52f865f054666e2637c0fd185f0cdc02f465f8cbe03e49d582a5160e29f404f8fc68cbf2c1c5c6865f12bb4dcc51f465f947e538471282a3054a03e40778b8d19ae18a43e593ab06da0a7c0f4895d194231bc31a865f123a22e46398d310b8a30ba639d3471bde31ca637ce0b0b8a31ba639cd8718e532861d9865d212e247445c93811956336466e8ca0995742b47eb825720a244ac65554e185462c4c1518b5b09aa037a27dc2a30c5213ec7eb54b584ae28ca7b1cf750dba095c7b14b8d86da11b21ffc25917190db61ff84610a8e0a9407e805f06da0d4c1e686e7293f051488a871486db4eac15280fd00be0f34151949f0c521184077829f03d20ecc9eb94b5222a44ac1b654b586b64ea4bf9845106e1527ea4f84612d89527e0f483cf054a0d4c97481e9079e1efc1ff846101de0ecca4f87092dde1b0c1548ebf31ee5a142a3549f83d20f3c1a987bf054a34dc0a28714a87f3bb48308e22a7a30d4c15d50458b8e183c7c443ff88c20a94b1b80fd054a017c9e880f9076641149d59115225662941b683fea7a30a9423082a30c521efc1d9841b1e3e16642c3916b150a4114b624a85a4f21b9c5425045854a03e407e829f05760d4c1ff937b028a41129c7c0fd054a017a1ffc1e9079a03bc1d9845106e20a7c90182a5222a05140fe81ff001e15cc1ff88c500f21e84951835aa71b0b8c09f53118f5a57d23bac77529c14a4e3dd98fea4934924899515b8b0e467c8b5876e810f021c06a8430a19b004ca7250bf810209ac05d41138226583a808d0bf086e404486650c7820a1a1caa15011a17e10ec7e39011200602ce07c80b2a02342fc21d8fc71e5a42fc21d8fc7214a4044949908d05e25ffc8258259006a042486a938d0e92217483682750172355487681cd218e3e047639092a18f02e40bc802922b6) (ReplayFast.packedGroup 6 0x21062538029218d20bea65828a902709742f4807723a6243cbf2473584b20d8c03d8f908c4b0414a3c4609820a07d4431800d058a00f4189910b2139181e409812a800b07d49b88687000a00a435c8f831ef63e0447e963d0bd23d842b885a1035e3d5227cc36320a50ece0839156874f1a1c94742d189825c5a127ce7322d9066e0f2819a82fb163c853406984d20ada022c1d92991002603481f9230200240be803106160c2402280fd22da04244c680672432246c1e58edf09f221d4219417d84d201a2022c04502fa4754034417d84e2011485382fd02fa011482e903f0d0e01c4082858f01fa01d42f580710056093a022c17d00d2095403882fd05c60b442c78749074e58f47d3802b02fe01146e543a79f421d242c7802b02fe4dc481a42d184e241340be806904e201c417e82e3224241bc157c17f00560414343836323a204ca0bec06905fa09c412a807106160b8c8388105215205f482a8fdb06c600ac0bf8133101220e442d8713240905f68278fcb020a00ac0bf9431272204ca004c06903f20954138807105fa0c2c18482e3230209a40be82d120e242a44b18009209e0abc7e54009a0aa3f6c86e8363001221048f942d180d209a40fc918104aa09c403882fd05c60b441d38fa720de419c81a802b087605fc2c787491b950e9e343837d209a411c7d0858f0e9210ec004950c86fb58f442e90c085a303f47db90a720ba40fc015858f1ff204143438075049f172c91d909d134a40720bec8ff094e41c482789631f960abc86b4069b0e605f44c683cb06a60ecc0348031040215d4138830b2b0201c417e86070cbe03f490c824f04a247bc150836102d222d416883a706fa2f9c30483a11c910df61be86c71f9118262e28be70742391a1d3c963074e1bf40bf809d13bd181e955817d04e226341e583530766172c01882010aee15d4aa2926706160c2407e9219123647bc303846508b62794b8b8431127e13bcb1c4607806203f4033804312364864ac082010aee15d41588505271210c43cb94dd2456649c34589c3013a0e9a0bec98d06a600c410085772a8a499c1858309255603f403394b902fa263430384652bf1181e07e80670086246c15893890f2e48ac2f7d92701bd05f64c683cb06a60ecc2e58069006208042ba958100aa09c403882fd0616197c07e9219049e094487591ef054205a445a8a3302fe05f41d38c2119ce33b44f78cee874f258c65986fd0f2a3f22034c3a7006208042ba958104e201c417e830b0612172c07e806900ce486401c94b921524274852905d0bde5a94a3845ef91fe23b4222843116fd0e9eaa292672b0200c4138807105fa0c2c4c68353074e01a607e80688b9700c40239168874f343c853901d214a42a482e81f10b421bf434394711242248c3ea85cb0c1e18244ca882680d3100c034982a85a3343c869825d1f523f643a4917484e309dc138859906120b4415186dd2c4a493491f951f174e01e40078f9d298265c40d18f351ec23dc451982571e8109c613b82d1247e1664b1286dd054609c418481a31822450ccb88079001e58ba138c3a705f248fc13882a304ee18a42cc80792286003c31385f308360bf439a98f106160c245d385ef1f3a5304cb8916b1d7e181c5c48cc1295225942e292948c0f0a8c31487bd11fe59c46d743a784ee0e9a2dec16d14190e9e6bd923f2286003c17e859904e221f41d3805505a2189c2f98cc3083618a49818ba700f23e74a6099711d7e28621d3c59905fa0c2c18482710b7a09dc39a82d104ee01e465a83a68b7b09c491f859905fa0a8c13b887d11ee3edc570812d071228fa1d3c8ff161501c603883a704e216649268277001e0d4c156834f05a219e40779625284a0a5a163c59904ee0af62f994fc81d713ac85e82bc818b01fc0758d5480e301c4163859904ee493430382f92c4a0bf431282a3174e09c4008923f0b7a0c2c184900708ba0314a7d8f9d06ba0c94cb881a31fea3304a5486fd12c9181e13b8ba704e248fc2cc83090c0e068c46182d08c0f0c2417e85bd0c0e166491f8277249a003c0088271105e217a39ad2552e6a1cd2461c2a32c4a65c461180791f3921f692a94ad0e69217e16880c50c4a32d47fa482f974e100c7fd82d10cf20314ab092b50c4a0d747ce832532e2068c50c460780e20c24a8f90048b7f46c413798388b7b0e9c76d83a70ce616541a9834f04ee09c42de926505f258947ce45bd8ce65b94af28f9c874f01c4163c309200902ee07e915d28f901c6184807101763e3a038c5bf0b7a0e9c163807106160c2480382fd05c6181c32fd4f72f7209a4905460782121d244cb8fe3087a122c1b1963d200205e4a85926f020213ac98590bd0a8a152c3de8f2e8b7f0c2417e8fe88b7b0c2c184900705fa16f21d3c30b0612401c17e83a70b7b1a1c7f443a786123ff418480bb00e20c2c80382c705fa3fa4171858f0e92180cb8685e90c2e242c47e86b30dee0f4c0fa882f22de16747f181af074a400c2d08fe0874b1654a1c40bba3062e0c01a830b0612401c163874900e2163c17e82e30cbe40447f481f50d0e0e9c13780812ffe46c405d82a30aea05e48a38361265a0e9461389811a2221f430385be874f1a1c3a4858f05c63ff47f188c306c60e9c7948905124216f4bc7465f8cbe0c2c1849007058e1d2403882fd05c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44240b4902b06260c7c07641af8002470ca2485772256095401b8025209a429c084800521a60bb48378e911d5a44248158313063e36e40b480ed82623e0c076817d931a0f2c8f7413186c2083c418882d113a44648f990c1297a111422594ed216d009600082e5214e00148698269035e47dc89581ff03fa4df48158f83200a1a64a248025172a00ec112840b094e3112014c40b2ea100269098480800b000461f8005028a01b401481a300e209a40044071a19e429c86b8771172a1d2c5d240098002413461f814500da00a40d190a71f92042495c8f8300e2001492b8025001e16543888ed1001240ac837803b020a0bac4bc97d9101204aa014c109005200040a28269000201b48538b9521ae30fc7e48071000a495c0128013001e4ae4826990f026241bc25382ae826341340f990a7172a3e0ca75902b00765ccc074d0c92cf203161ea810729250026000925700260c842ca814504d21c44004954901d26344b6c8229241e1c7c0e387d280e301b480240298cfe165400087110051018e583805b137d00a6945868f0d12318a004c3210d2a03a43b1875d0f4218fcc414005800230fc0368699214d0006171807100020414002800900c60c24014838d10c20a2a014c2c500c601c40028029000209c406290b7094e54440be81311f9103160629183000a00f41e882c500c601c40148001020a07d413882fd05c60e9c7e4990f00ee197c8604309858a0314031800900e200140148001020a07d413882fd06120b8c8c186991f920ddc32f81af218240ac1e9807700760e9e253949286ef41341b1882f04aa095cc40929c861716acae142c585c601c4000800500c6163c00487491081082e1518a6c82671d2412c8376818b0b8c038800500c6000431280710002002403181330e92163c8ba80c5001200041b083630b7e412a099c271026505f6004800104e20d841b185bf2099031613880c502670b8c0388001000a018c31290d2826301c4004817f00c600140148001020a07d413882e3055e0e9c099904d0626203ca2f910b218240ac1e9807700761f5a062c2710616343c00080630012001403882e3018a18947e340c58e92129c487407f84b209747d2406380e20014031800900520004082827105fa0c2c171807f006a2e0c07c82752186564405c904f02f21cd49c8812a80ff04147e5817f04ba04ac404880d10721fd4a18904f0cbe430c4b1945680c709c418590d680130c2c854800500c60024203909c8013018c20182e300e20024000800504e205f4014830b061259cc2d5813126d1018e171807100020014138817d00520c2c184848b214a165403185ab026221f2031c20b082e018c17180710002001403f827102fa0314014810503ea0c2c184909d07a200f447f937129261d1c03a9511214617e481f8fe50765082e17180710002001403f8063005204140fa830b0612427c1e980770416427401e88ff2925082e17180710002001403f827102fa031484f810500c600a40fa83d300ee181c455841f0d0e17a441286391252122c779830b06120f7447f86b928464a3ca4987410df20ebc01d85a480c70b8c0388001000a01fc138817d005204140fa830b0612122c85281310952216c162910d0b2a00a4405880f0fce018c049867f074a493c2d5909d203e0f443eb40638626018c02e820b00725dfc80e448b85c601c4000862500090ece1d990a08903089488b40c584e2429a03fc271214e031403f81790b1e0004038800500520414185830905c612a409888c310b60b141898595005204140fa8fb709161202098c1050dee23fc93d8130891700a424587eb11fe203c09844a9901223fc0984481806a1202245c0db0546493c2f1901f0c25120605a946500e6020cbbf882b203e1f3a062c2e300e200040028625214901fe03f91831f6d01fe2c7807f0bd600043438071000a00a408281f505c604247db90a5006a2e0c84f83d300f6120480e8609125220944a8859d2146454413a80c489030f4c03d939880ff01c4002802900020414171807f0266202442d828b06c23edc2df903e80ff129c038400584e200247c180091ee20004004827100e20b8c3f688630b1e1d240028f4102fe0974487848b09523d847bf8fe52ed6204c7bd400580e2218c0008009000a05e44768f6109d2217432d8f7a800b218c3a487ed0002002403882e30212001403f8f6109d20dde1b1882e80ff00d417e91b104de5ffc2df88ed0aea01fc1bb819721e249fc3c884ec800b1d242c78001001209c403882fd05c63dfc254963d1ec246cc240800491db00d485f47ed8fda23b2487c02b02fe4dc2476c30b001209c468788ed0e923e12476c30b00123e14185800906125bac00080712c7a45d41b08f7d1ec253c42df8f408fdb0c2c004800100e20c24b7587ed10c700241858f848fdb58f47be8f6129e246cc7a0400180120bf47b380710052218c00082fd061641c482e91830fda05fc7d348c38b2a16ac43ec40d0bc121d6232879290c709c417e906e80030bf4138906f05fa41b417e80091ece0bf418590710dfa000242fc275299d00062058000902303e4bff400185c60bf4038830b20e2217c3a480008fdb1d242c78fa72d0209746e58813206a197c83340018052129c2b4892710221fb4001800102f205fc02e8fa701b625aa42fc2fd20b9) (q (ReplayFast.packedGroup 6 0x24645858ef12c092ea654183e70546328459e8b0b17523344446891908c23352668d76f2b062d049b98a4497530a8c59e97210f860ef40ec8a4526e62d045d48b1b2c0a2454488976d1bde2ce2650c461198632840ec8cd5148a247c9b988911a8a2d02650ccd12d86223448c92b30b8e32847134cd596164acc5944cd19c0618d41518f872ded330e1518b3c998316ec6df4cb58d8a4df2659cad106722ae2655ccab071e0e5c6bb4cab9a020e4c6544be18c122f82651c7a10e5e2d92650c60f0cb932763559098992b18349574c8f81fa321e000805e829f1b9c327921107d643ac0a784f72fa501163d8912900893206b3387bb090931f633f87110bc516e69a985b918c131cec33901286d345e41b4815d17f9318e51981d903ae27aa136c67908e209b4bfc8109854e4e52083c109020d03ae08480ea80e304240384c618212456a07bc10901ed05f6084817c8973042425c4c5d821265b209ec10902790466084811898b70424a284b9182122e4262cc1092289312e0848e8e89db04242764c458212318a332c1090cc930fe0849744987b04249b64c3b82124ef241fc109107d25d608489748913042424440c982120322044c10901110dc608483709873042470f4c358212625a4ccc109133130ce0848ea09863042466a413b821204ea3edc1090fb502ae08480aa985704246e048f5821223d2614c1091b21309e084979a984b04249254c2382125a72610c1091d5130660848cf2934704244d14c11821262220a1c10902852fa608498ca97cf0424c6a4bb5821242525d3c10932612e8e084931a973f04249204b9582125fea126c10904992e3e0849556971b0424c374b8b821265f25c4c1091b1d2e0e084995e96ff042469a4b77821265125b8c109308d2db60848cd08bef04242fb4b6b821264a25b2c10932c12d16084983a95f30424c974acf8212651a565c10931ed2896084985494330424c364a17821247c2506c109307d087e084821e93e30424c1b49ef821261a24d2c1092a31265e0849384932b0424c104981821250ca4bcc109301d1e2e084878a8ab304242ac4135821204d24b5c10923dd259608491be92a3042457c4677821219da49ec1091e41248e084916a89ef042427b490f82124622484c10922ed230e0848c4a90cb0424432486d821221b243ec1091769218e0848f2e90c30424792485d82123c6242dc1091e1121060848f028237042408d483182123b7a417c10912791c2e084870a905b042475f482b821246aa414c1091d71204e0848e688f4304243d041d38212074a35dc5470d762d12407c1093091203600092e8901705a4be448098212658a3fac2b90d4604942d247edaeb600048cd47eb821258b479747d7825a307ccc48f6e8f9f0424668801d2b251d2e1c28ff48e8b047492a474184260ab239ac1dd0c6a030c99895d08e27408c1108f768b6b16d4ca746f985d60bb480346d5984a2fa463041138212044a35cc38115c51a66304868f827e3fd232fc1d915e9196e08481e5016246aa31cc6c10d92161a312c2c12efd184e0bc813f0c12346c36790068c1305e4303cb1b32e62ad2169c01305a664522c4c58909d117e612e91d28b7f000475682028a0f071c22785068b4b000418844e980024b2a254d09d080e3dc211cc23900bd122e014805e890b04245c544818546111683b892a886b42f4226853b08d90f4e084867113310ece14992ee875f1ba4a8343a7855a01e4158407f80fe415412b8fda86ef2b141cc8a3686cf3b544f88a328613371c6f0860b1bb90bf65148a250c16285a172c66f2dfd0b162d0882885170a6c238427188ce153211cc00123d9083e80890d2837307941aa41af81be28c40acc12914ad04c636a8fc0825700041aa4107838e05ac3c540eda8da668a074c75d0ec63b4a06ec5ad1eb901c6784871c80cf1ed4689402980020512004c03b00521bf40044025800a0004869802501da019c03880dd04aa09d49fd904d1c4624241aa8f8306260c74098902a81bb019c0388169004a4fec076800123da07fca018e232b163ab47f34071804a4134853800101ba47b47e4825700e1037612a912100e3009482690a7066e000400280ed00ce0564038906f23b60314095836721ae43243429005020e59e40bc81f321a601d4015950501d220244068039223622f43fa84850142036c05f85cd1f06015c06e820f037230f2095d6791a7d01c60ac8025209a429c00083630256429c012904d06c6019c0bc80ed00e24012095d1ed1946095c7e44071820a09548908075005604ac404883910b61c4c11c406780ce056403840c5800203120acc0ed200a429c00082eb172a41bc062cef900265522038c001214e009482680ed051609c451b40678002429c012904d01da0a2c80281f30212545c1628ecf0062263486b8b95035e0a6445a82a5054e0f2c13a806723de4484c878699007205640158071173e2e3c5d28ba3018a14243a2929f086a5022162c0ed200a0094853800521a600047c182c50d3228dc51882eb172a08948378ef923ea433481542c581da009400090a7209a0a2c0489120851747b47e48699296909c613a8698841f0c4c18e8f3a835f5724b3c40ed800204fc0d78001004a413485380ed20de4feca4b40ed8002470c2bb912b04aa00dc012904d021200148698e911d5a) (ReplayFast.packedGroup 6 0xc78e824d1e2e104c245424d88063c8c2aa85530a9e1bf412b824d094e126c2518eb71e1a3c441f08f07083e229c46684de87c3112cbd98d5b29ad093612b8f230dfa100c2aa85510aa6153c26c88cb227222f420f97971e0e3c34225945f049a3b2c21e825b1e2213ac67a42579e463c0437e84030aa6153ca2e889b119a136425384a304ae03f41d4ceb71e220abe5c4923284af16ec20a424d8a9e093422c8e32849b155471341ad8aaa153c151843308b61194716809d1441000e001840304ee15542a98599035a104c2068e8d1e0200f41f18899114a19c4a7f9187036f3b2c6d98f06835b06b474f800304ee3c8c2aa8f170dfa06dc233845919360be438d8cf917ee027c71741b7800609dc2a781b705f21c6c6858a2f013a39020dbc00304ee15542a782a308ba18a472a8b851cb9000e0db81ad1e46000c2a8854f1d3e3c4421c84a3083a229c46e8535030a3bca001c2771e4606b40db859900060b1c157825704f226547808e9f1d6e0f841d4849b1e1a218c912824d0dde3fc4c1a8f1709ca3b2a1f0c405080e3c5cac08e8c875315542a9854f07523b2c6d988a71146233444b84d928ba0f8437b8f170b3a496a1d4c6dd0bea23dc389862a84af09dc157859904f206dc0018f231d6e268c786849b2f2e23044528db304ae3b2a157c6750eca18a213cc667260506de1638f0680070b1c7838f23035a09dc16384a70006229c6d982791d95000e74f800300ee15542a888fd036e22ac211856d1de60bdc35b41b7836e09e62cc82578cf253fa0dbc8431d9623741d48f110aa21f642438f0d1de605fc17b82af04ae28cc76c91f30b3206dc1b086290c561cf4a26867504f2248cb5086f31a050ea62a8854f08725e42001c5530a9e129c0018ea31d4e164433893ed29fe0ea474986f71b66229c46684dc8007129c2f38f270ce216449f693030be20ea438586f71dce0bd40018ef68bcf01dc78b86710b2215542a8945327da4c0c39f85e70be20ea421186f70e16229c77188fd05ea15a213cc5550aa2153c67a845f1a09000e2a9854f02fe13744688002835b09e40d647278f8652220d6c0f903591c4e2a8854f26e64d9c73241b78aa2153c39341ad8cf21c4c0488603311a18a43c08551035a06dc3bc854f26e64d9c73e923714591c4e33c94690c5202e43b682b68abb1cecb5044e5a8ba44c46d944338aaa153c232845b04ee33da185d2850532561210cd1b52d7a2792076c46500dd017649c805c8157104c23b405d8072017419b8585055a02ac495989d0dda0c5c19b892b2226246c2e692831d363a44c93927c8157104419b8585007201bc9f8871b23f65af437486a3155a449c232959b2cfe642c29087a90ac2239440589112a961c943a983810ab902866328b2480bb00e415a833703ca0ac48cd87850f0e3c1441e949d006209a49e2921912d64c3c0b5905700ba0d0c4db8acd15b22b5c56a8ac70fc22a4a02ecdb5164a27345ab8aa916a213945ad403981fa078c15180f9007230bc208829b054a017489d89ef0432059c0b5857b320a45542198d1280bb30bc01c82a50822449c14d805d0b760a9468799050c16197448991a9123a23ac13b85950e260284233967f2f7a06ac1de8ac9231e2a5a050c2a51a1e182c90e830b296501766178039054a343c208912704ee3d643059904807301e407c81e3166e30bc14d82770072655480a8d1300ba080c2b9857521ee02aa02ec29b03c6003c01b821b1e865fbc7d1857b176900e66178b37053610440f182a3066e07e401c95e501da493c23381c505820c0cb74403983c603e4617972f03ee09a413b8b370536480c208825501b605e469a971f1a623d1c6a2832705920c0c0e981a3021605ac284803919fa3e24828802700ea02843f987e72b3a017267ec2a3183617142e3990708ba119c83f8cfd2b7a365a6a2d3fb2bfe35141138f771ed20d8c7b24d45a15a41cc8284d35866e3a1c19b8c2f08221c6c695d1d72dd1344ebb58227041d2cde07c81e3054630bc6958d128997132c59b4d2b866e1654695989d0d1241dc0fb8303248e48c2689cc2f082203e419b82771eb234c44b48d2b039a344a698c2a318365c7c30593a116bd34ae4b495392fde346e18191c29a2709a40f183370aee07e42cd8f3f316a602c9e28b8a995b568c6568d670c2235f2688cefd1715343e1518b0105460cfc56c4c8199021b3a65fcdb11a9a34fc1c08d7688ab21f45cf845508e2191465f95e109210fe61fd83f910ba05a48f44cf3aba258c49104cf1a1a210f486b4ced92c610ec24d90ba99cf0774b9f4cdd907a0ad266cccd9080e10147c04cd99ef242d21fdc13507f52b9e2958ae699af667caf94cd5826a5422661c3af153d328620b92d8875f0a6c1d78a64975318d497d43af95060f9c5d48cc308ce33441d78ca11cde0e5c306845d2e763932650c3af07ce2a0c5d48cc31942117466a93192a5663b47134ca18546328266ac39716810ebe66a83e715062ea466184671636183c1d7845d19ad0ebe19b834531ea0ebc55c4cd799a25bdc31a8b2899ab0f9c5418ba91986119c66882a3077649f46f4888d12321174594863525625b3c71b4ca18c1e56ea5d4c2a3167a0f9c5d48cd11506328419b834531ea5c8455c8b0b0b8e0ebc5a0999f2edd33460f08b3a99432a0c1f396c3111a))) (q (ReplayFast.packedGroup 6 0x15442a9854f1cee395429f845b1c7639ec7cb97ad1cf1064603981911e21020e0398e9f0aaa15442a9854f0106385c70c8e0508c237dc509809b17a6065e29e816b03ce0672041c0731d6e3a7c00185550aa2154c2a78197036e3c440c08bcf17ae2f545e6846108be10e421e8f071e3a10942cb944b0ec21cbc04141b7832e01cc75b8e9f0aaa06dc2b28563043607ec75b81991799086e2308b0883f715542a8821b01362f3c5ea81fb17a1086e2aa8551142a284450781fb893a073c4d28f0c836f065c2a780731d6e3a7c5eb819982fe3bca0cbc0731d6e3a7c2aa85510a9e065c0cc81b71c3638246fd8e0f039f000c24e8f0d0d2613ac1268f1d0b2e526c32588b700c906de2a8853d161d06662aa8551033215942b1853d1c0e38342288453093a2b2c78641998a9e2c420cbce9f0aaa153c7888197033238242258f07087237ea0cccf1100e63a7c2aa855103ce06740b58e07089637e421c8f06832f3c440398e9f000615542a8819726e6079c0ce81c702d6381c22f8df91a9210f478e419780e655b400185550aa2153c70d8e092ae205ac2cd88f32ea9064628481a282c310744509456826710e420e4121861e00dc2b28c5c8227164c45440f78aa2153c0c2874d0a7102d649c8e8c810711dc2389373089a28945e94073a3ae000a028c5f318b23a7201ed3c10ac61e82006c5f11051000e79180510006128c788400380e6014400680031e4615442a78e9f1e3a3c443a381131e0e020c01e88d9016900f60068e9f1e46000c78e80511e22044c78380830e8e01cc2a8854f007a02d629b8179006a02d201ec8df124e3c8c3e880031e3a014478881131e0e1d1c07b85550aa2153c01e8f010896393472587691ca100f62aa8553007a53b41f183e91e2e100c2ce856b2aca1bdc9b440f780e6014400680031e4615442a78e9f1e3a3c44746874701ee044c783808328fa5d5c78081790a6e23643e8825724763b0a089c43702c103de02882351e2101ce00680f91d3d0146791854f02423adc2538051167615542308b2880a33c8c0908eb7094e044c07b80031e3a014405c8255006a23b405a8ecb1de601cc041813306fa1d2417b88ab114e3b6442188fd1f2215a41b0870122463b8a099c083010206da090c1132bce0142089cf2300063c742c780511e1a0b7cbcb88bd1242044c75b8ef30e925b9c1718ea482273c8c16f8f0d2f2e22f449080031e3a458c77940f79e46000c78e858f00a215440cc8eb71de6129c3a482f701ee3c343ef848681ef3c8c0288ef303323adc0018f1d05ee05e4089826f1d9604cc76c80b1015202bc0c8819701ee048478380231b6609ec09a88a31d863c0444b825682273c8c0018f1d00a23bcc3a481991d6e129c0898259039e3b2a089c11326e634020e7c81100a1044e2a8854f1a0a14fc68641018332044a028ce9f001b0ea41898f230202163c00685510aa6153c783821b1e1a0f543429797118e22fc3ec8843112e073c236844b1e02095c761805129ee269c73b8ecb27be17acabf857104fa5282028c3a91e0e073c0068f230202086c786846d08963c0422783132f2e230446d80511e2222fc44b85530a9e13cc2138e6127be07ec0de84bc83f7095c7618553132e074cbbf862d1e2e00c4a148e8c839f3c8c080831304363c34bcb88c111b6014478883a91e0e000c0fd8769039d07ee18985511671073e2aa85530a7a2c6c0fd845f08c2073c17e809b17f507ee7288bed0c16026c72782a31439073e29e84f10ac6113422584612a4e109c0e7836703f658e210dc3a91e0e0c4c08080031e46086c7888747087a14cc46e890b129e3b2c1f094f70ed238e21f0c54f1c65086e1d48f07062615442a784eb1cca0ea47838fe51d9601d408085eb09d642f430283131e46163c00685630aca218c3c592351d6e00ac1f0844b08be3c0410d8f1707ca579476c91cb1d850f9600380012912178a1f0c08b16ca12dc0e943a986263c8c080843b0aaa107c45388dd0a663c442a8854f1c6238cc29d8e390e923bca189c2351e22040400680031e460b7c189811707523c1c27594d732a242f42c0869b10da55f42b193432d8a606c2a143a98aaa17a421d841f227224142fc8ef28627129c75b42df89363c3212bc5550aa6572a126c43b1e0d08d62518f228437154c2a784050dfa5764a2e410180063c72006c003001a3c72028c43d0a65003679184030aaa154c0068413081a3a34780803d07c6227c44d889910862334452841f1e0e014424d84a32f663c3478896951fca3b6476594311de501462a9854f09b5003678b8f230806154c2a7800d1d1a103c07e8f0128ba1bf444d88cd09b2129c25183a8801b009c791858f049a100c2aa855300a23c041e8945d0b3e254c01e889f1dc6210c13480011de63b2ca1881f30bd601d4a778ed907ca00341b0868302020b7a028cf230806093412b85550aa6153c37e80510e36137c4659139083e3c1c2258c8480a31bf412b85530a9e00040288ec30012445c75b8903006e233c26c849b26963c32028d1b70b6e01448858ed904360c4c13e823504d23b2a11ac2550bd608d47794257804e163c12a8225044e3b0c771826900023bcc76581f30bd601d412b8f01236e480c8858ed904fa0c4c11a42578aa60f44a2e859f28ea227441181010d061a1ca728ed8849b) (q (ReplayFast.packedGroup 6 0x3e6c052448582a2637a241c00f002e3e6c9874475866e5274495443987d6035c3278c18886f148458d44338f7649ac0409194884f14bc58d4423854e017a20fc6192eb910763069320880f48b41ce91df27c1101628491cc87ef08ec15b43e9ab02017a17ac12915650bbe201800900aa0bbc17a85bb082a3eb47d391b71f310026112800881b709dc32980db07d2166415882b7057a0be402f883d081e61da1fac1df03ae292a1f4c0db101a39c21f2cb7122d90f8e2d382a31e6d0f8655a8a750c1e2b021d4d7d30d26575a1bec27500590566518815914c900b68f6800104ea0a8c01684c686db19fca894335869a3c4a18ecb072b622c6a125c947056105c6233836c819701e4180835f06021b0ca07830104961a54361870901960d5418e986104ee1ee403b8313131a552439883792a2e1e840b8864b2ad603e4101800f1b0659f466c8b07027e118cb86943715660e4451f424b86021a54361870904d2032e3dc8335063a0ab490380cb1e1e0a5c398966904950cd616e811d003a30a2189c71106bd0bf607e841501fe03bc22e81350906074a16fd7d700bd0ace5278a3d068e28da14fc59310b6177a13dc59b00ee1a5418286d084e70ccc0b2874083370fd41f8846c810309dc42240778d8602043ad80770c325c6c33b407781021d6c3b386bd0d861b143dc937300ee06444f887a11e1e5274c7586e5174e60d4bd1935526ce440c99d9851003632ec06cccb320e901de04086c300ed020606c93550e62066c135808122ca59344f8805e83371ee48ca80d9265a5a5436286bd1d2e4d5439886c326e6066c87f9137292a618c31f802f2dde0a3c6c1846c8337036435e81690e621b0c9b9958b033627c4b77863f08e5066e06c81692b16066c3dc86c50d7a4d349aa87310d86059413d8edd33565c6a06cc0d902ca09cc02f427b8e0e21041598c3084e71b14a0941b982ca017a07bc35504263e7206cc0d90eba03dc8eb81a281b31ee48ca80d922061c4438486bd0d861b149b989f12dde481c31f81b9056a26341aa81e301de11b45c5841524ea2544b0040d98e121ee48ca86bd0d861b14139835501b25bbc903863f03730e9c9b982a508e5036635e87b9232a1c24aeb86c50d8609cc0dc835526e61e84416875d2e460fcc1fb807904f632d46a580d91596196cbb1427b854211d2139d5d702aa3c4c8ac92072d2a1e84a55833484df1d6c3b086651849000e001829e84af000c32a424d80064d7211ac0030bc9086e001913c83f7000ca0341cf800620820dbc003100d06b600188fa83331b04364864a832320a424240f581ea645208ac115064104ce97f81b129a104360868e2117ae14bc707410db23e630c70a40f78d8609d436291ea80671e3c15190ed017215cca5689950e3e09cc9c4829700664362039c59310c2161a028c5930b56513a001c0511e5a000a006d105001a15ec2d4915500e61d6c3d0400da20a164cbb4800d0b0d02d627586051871020e2308b1880ef09dc98140738b2e1d8433a862280a301cc2018e9f000601dc78880b51e2e164c33f98151d860144783810d02650146788867f0006164c20198151d863bcc0288f1d087a03dc46c87d1010501462c985f300a2512c38691850eb6216a05dc6712dc502d603984051e02102c2e58e8c80ef000c03b8f1d0ece3e5c03b86791e3901de03984031d3e01dc151819103323a348ae80b5089a595205ac2a3080645742b780bb1e02000c05a85930cf620a40cec85b0bc10666205867f1e2d064632985551e0e093420f85e92272241433f8f170b163bcc12e861480ef01cc74f807703223a342019160832306442058f168323100c0c88f0720424f0423685650ac6101c42d85591e010646af28ec30aaa107c086c8a3112e020e79b82570b563c0203bc0731d3e153c03b846101060934590408388963c0420380fd1d1901de039840308ee01cc74f8003010614ec0c8824d00ee1a0c3498695021a3b6203bc0771de5064629d85630006112c22684f11e02122405ac4051e2d01de2aa8f07083e22ac3fc8077049a000c12e97e50fde3ada041ce9f00e6154458f824d08963c042028407016a3c5a039c003010606b422d81b702c201cc78e41618ece3e5a039ce9f00e63adc0418191033206740d6845b036e05842a8854f039e3994735853f3165073e74f80731d6e020c0c88199033a06b422d81b702c20fac2a8854f039e2d320b0c179005615442a78e3d1c7e14fc7218f971c663c7424e860d1e1a05842758f06836f06440418e9f00e6068c0cc41ad833a3a7c03980831d6e15542a781b71c5a153c2aa85511cae11cc0d68f1d087a093478884eb1e1a127472641b79d3e01cc0418191033215442a7819d0aaa395c0b5958a833b3a7c0398083032206642aa855108b211949b988151e3a065c72c8e2b0c16396a0ccceb70aaa067422c846708ca06dc0cc8bde836f15542a8819913b22fc45fa809d146609dc78e843d0c163c4429d8bf8833b15542a7819d03322fca0cec54f033a06645f2419d88ba116c00185510a9e066460489dd1816027451982771e3a10f4126860b1e22113421284f1181e1d8c2cd8a248323020c74f85530a9e06440ce8c071caa117471d809b145506762aa855308ce11645f78e290136287a0c8c0830aaa15442a98191033a116429e8e52833b) (ReplayFast.packedGroup 6 0x2bd41ef8b210f6e19fc15189bf03ba1cf438985608e7b1b9ca1087c12e465aa4361863f0f411c4e21b8b268d6f0f7c33bd7a1160d0f7e15189bf15ea07741ef8b2514c25c7ca64888f10061ada1efc2a3137e2bd42328b0708be2c6438986e70dd22c7456683df0cee2982389c2a308be2c6423287130cfe2bd44df80c300c6523c39e8b272dbe2ad239ec0c303ba47fca479111164e22349b983c107222902389c67f066e3a1cc8246b788ca2c1c971845f16311a6e31a80c3245a4bfc593937314811a6607e918a8d0b18247f7468396462c6457a952b164119ee991936b13a21cc400e8c728cef030c02d833f25c60c643fd8777254904d6225846d20424f042b28563026a283233ac03100bd19c66de8f848ccf2c04560834716b519960ee8b008cb71aa458d4659972664645ff4657ae3e5544c8246558ae615ec10998748c9b552c52d462d8d8619320a1d651028518ae80284a721ad189e3b5854c80e719b403946238dca1744cb7461f8f8264b230ac6e72bf6011c01145fd81fa246a2fcc13f03c631722f8c011002e4d0c08544b3907a12ca1d7c3af0559179e0ee85868bcb165442d85dc862f1a6452040dd8dd20b2418b9641053603748fd45e1a3f611b466c98cd0f8621722d9c86f047665022cfd5070f721b143c785a92d311676374930e892b1fac24a4599abc2046a2cbc67908e2137c23944839f3e120cab18fee89073eb47cf8597058e43e409284828b2f3e7c12a80ab1d31164615183a68b0f1eac4a2957a8ad7182c3d386ab0b0e567c32c877b0ad5161e355877f0efa5cf4b51456ba3be1d422aac15d275914ce00091f689f3325c495441bb05e486a143c9a1158500262058008836f06dc42a828687b709dc41e84b30562106c1ed85970c4e17cc29990ea883709dc158883d09661efc20d85f50be6528ca2a441b84ee0ac43df841b0b2e5bca20dc71b057b106c9ca83cf037e09dc2c882b10c9e0af46ef44b380f211ca20dc079083620f4239441b85f211c21d9c09b013a28ca1b3c65d245234f2193c2cd0b4909e64b48da281e704fc7f780bb85ea2c2a05cc277015719e405d80f30ece1c6c055832704f223dc05c8fb51f56338c5ed8395272a370a13cd6f1064e1d9c05d871b0cf2106c78f80f30eca5a5cb3794bb08c21664981960704f22204b0492350b4a36b4559427984f22eaa193c76701761c6c33c910107b502ae3b380bb0e3619e405593732d890bce6b695e31af10a2e5209891146509e69b9883d1792336a05dc6730175065609f94371fdd02ee05587650ebe216c05d40f38eca1d7c20182f301e616440ce40f381e60bcc20190170ebe1d9c3b289512d32065430f87650ebe24245f3845105150656375966e81e71d943af8767032a4dcc2cc901704f219e44a8890900be405c201945901e656242598fad08c222041b34195832a0bce19384030eca1d7c2c8885b0ece0bccc3d8c26864f1d9c38d42f38ece350438d42f18d9e57bc80342d589f242ba10ec21105a9056e17982f1200d003600694050d7a212a082d431020a056a0e8c9c3167a0f9ca9a8b28822315ac0888b47009a56e2088c3b3022201348a985ad043a0cac19393f5062216b4026821d02aa15540e843b3809a5dfc02683b30b2615ac02685870e1a3b422c3c32b0f4216b403985fd0bee15ac2c382752a29161e43085930b5a0cac3d0919f0ad615b60fb97748ad7454c1f44111a2a654a4088805e807b116401e45698806509c7984111a3ae454c02692ef053a165492785ad043a0cac38c95e527ea0a6c0888037004653d48c09515064e0554149840d08e6034421485872a4641922aac5ad009a087419392ef05c6454c14985551b5a156617192888aab16b45c78c808aa70b8c1ad408591c2639c2178cb7010a074a2a8caf5164e4cf458f454f95ea2c9c4028b1e80c7018c530453fa3d2216a29cd78914ad14de08f95f68a6b31dc6488c990a56322a299c277081e017a279d94b06bd139642d8951082902ae05584dd81fa426c0b0c277101902ae26f827702c2137417c871b0156017a235c46b19a5137e23382f908ce09dc41e997889bb05841ed420b841629c45188a6123ba29aa26dd68715dd13660009256897b14942958b3a896f2b043058ac4894729c4536860b14c1126e9d49159134a5a54bf98835313d122e0ef96d489130adc11f82b4835b195c42c81ac890b4e6c241c1830346290223ac209126e1dfc18d441f8e0e17dc03942f585ea28fa208c18314810ee68af84010b660ee21dbd3a114e109ce3db87a90f5d0206b3f8a6a80670cdca4e803301020294139893d06531ba46d14273866e00cc03b8081014a527482d8da2848b091438b841f1a6d091633992f8814b25cc33994168103020419b84112201020619b949d08220ada019c03326e60cdc29f8d9b08e900ce12280a508ea0cdca4e841101020ab415b87bb0c8a1e8439580330ee209ec364832f04263182019c0810f7619143d0949d076e09cc109803321f502069a9808112cd091619b8244814b0cdca4e989d08ea104419b8485010212240528b6b06522c32052c1e3293a50ac4b38483014a068c09c8fec89130a8c2088485066e527481886dd1f39121623a833708224dcc242853f1b35121e3ae87630f4112160f1949d28561dc49a99643090a0ccc19895550346)))) (q (q (ReplayFast.packedGroup 6 0xc593838107322b8c52081a782d20b244a540db808a019c4df821916462bd4ae8888710e6264c58c81dd0806000c59387a714c2018c15a85c70632557c06b864f133a06c410382970efa08bc11d961115c501160338b1b04322c8c0018b270f4e20f403c89bf053201145308a9b0356171c8c88913235213548c78b2506a22b32033cb1b2b6208645918a610b8e000c5938a7f0c1a2c6c0338a41074214bc06d8af50cbe5adc3be841c81b7000c5938b1b00ce29042978a7f07420864591860d01b6245448887570d5e524455a40db84322c8c53085c70006663c593406784322c8c53085c700062c9c53f8b1b00ce2bd4bb08ab50d5e036c48a998e81b7000c593839d04322c8c30688471222099c3ab946b01221424392933f15c501ee98f81a725a9019e0018b2714fe0e5c10c8b230c1a18a403389bf08c22c6431a922d2dfa03f448e81ab117211241ee95c280cf1f0c0f38003164e29fc1cb8219164618343148b1b0f4e0774af9953319ae5d2c4448b190b761df43178637122210743a88a9b0d46127c06b8557101e4322022c2191646000c59387a705322984b068a9a803f1b5c38a4003803e2c1cbd08b1b0006011453f80db15ea0864591937314820e540338517163e1da43018ba91632118410c8b23003e011453f80db15ea29043da89bf00c64ada033c04514fe036c57a821916464dcc5209583111e0e5403389bf0132465a033c04514fe036c57a821916464dcc5209583111a246400f8b0708c22c649598a60803f01ec00f400380061b144f2806700f7011453f80db15ea086459193731482560c44689190f6a11642338b190d3626fa033c0030d8a0c72001c0db15ea011453f8ab5071e000c9b98316800727940018676808b019c35182191646298403d8b250b8a036cb8f8af513ca4dcc520865f008a1dfcada406784ee036c03d971f15ea1dc42849713038209dc3b8850901b601ecb8f821916462bd43da93730ed238745208b1f15c652a40338db7110e049443996450b49070603d80db2e3e0d7c11b407b84ee036c0e08fd300f608de0b2822b948204fc342407b8382298410c8b2300062c1c2e3807b00ee1c44520813f0c12400a03dc0db03823f4c55a8a6104322c8c0018b070b8e1ee412a8af50f6a604c3b897710e62142458f8ae306f654b44478887111a2214439891925e64bd4959807b290617b44558843232208da0e0c0010381045611791e31535036e53082191646036c2e285c7164a000c58340db81b60f2c19b821916460aac59280031e360d4403c8063022a2b344df82991536030411542ab85f2045415282aa85f3000406d42ab84322c8c3d68ab5022a0a6454d82f9163a1b6415542f984322c8c08a8299153618dc06d86f706b626fc17c8913235224dc8f18207045e618217cc21916460ba63d697c485570aac49989192f890aae10c8b230f5a036c19b87050d5a2c6a06dc0db107a2c84a4e8a4104322c8c58d96f1137e4efc54d8299022a1b144f240db907a52743df821916465bc4c7f80db137d09ee31a80ab88b22c6200fc9e50007000c9b980ab04f62b8a001ca410006119c590801f0d8a2ad458d852305d22bd41c89318803f000c23382ab003e5ff408a42ab84ee4f2a00fcaf50006119c520821914fe0e5400f860308ba1a0a00fc00308ce4f2a001c01f15c6000c15584df1c39000e520977b137e086459186c5156a2c6c09f86091fea0e6c1c88a7f15ea0a645308a9b0182000c9df8b208007007c57186c5156a290409f86091fea0e4457a839b14fe0a6454d8a610d861af410c8b2309be4cdc58f815f107a0d44566874500062ddc0a3814b22f62c7200fc01f04f50aae10c827b15c602ac520873116424f2cc9b827705f2142453f979507b62bd2055c731006601dc9e29813326e1b7413b82f9015509ee13d807700662c843dc8b1b05565d8457a926b163e142c4a642ab84f60aac59042e9854a0452155c0770f7246f437397230e2a1e8402982aa84f708645918b210f6629040ae827b0d8a2ad43048b1b070a496213dd3cb14822c8458d852304322c8c13b8a7f0712469c4df831716fe46d200fc4df04f61da458f8a4108ce5dec1748ab51f72007a174cb1b14820b8ccb991e72efa04fc8038acd05d2531c3cc8af484f729043628ab5027e18243a54115822a54849be8770822b47b4155827b0f7e2ad453f850907be0f2c1e1839b070629045718731265a4a1c08a87a0878709ec53f91ed2a424df40fe80110786536a1efc7bf04322c8c41e8eed2de22c8452089bf0736469a1e1c7bf116a4de43b542abaa424df4b0f427b94fe2ad457a838f04322c8c3da8fd30786223448c82b714c203f41188b21129a142402f879f09e61cbcb69423184322c8c2338461160e4acc58c42198462086415082a714fe09ec33c91ed055509ee10c82a714fe0a841ef8231156a1f241c1839b15c6290439893c504f619a430e86190cf50f7e5938231156a086415082a714fe0e748f692e905574deca6d427b855609ec9964231843208c458383df1642524418e43df8abe5e82118c465164208642af845b163208c41a989e484630a8c4df80c304321f241538eed14fe2904150809920822a6c9f48b27045e08c4cc98ae284331c4c19b86b707be0862389c3df13ca0f7c5908af522fa223c47591bd0d6e) (q (ReplayFast.packedGroup 6 0x119c3e6827705365ba405e980106be0bfcc2240bd88ce11740f180fd054624ac1ae89e52e2e03bc01b85391fda1054ae6936307de02f49e084b884f309e4c4e44e38d12138a32bcf571efd19266788fca8c8b0a44901462d88e65c3c23b461d8e0629ba176c61d200e3fd41768fea8c3b187482f82f720e1187617590aa8c331efc8ca46098c8a4e2212ec25d21dd17b6b4a85a48bcf0e441c78a328aab1ee43164551870a15522a7c7390fed041e0dd81068a73054c7a940718dca01c21efc78507bd059e0e281668a2f056c6cf44fd8bee13f2078c0f1244d07260e381c8891b1bac24644ed800219d224fc46707c5112601483e885a7007416941c38002070a147c66d051d096630d8648827b04f462e415782ae1e82051c259014510de1dd8de888670b249224427b0e22fa20c3c51b030d0f7e3c884ec8787164c622416782ce55021c4c3371e7d0876000821c81930324ac5431d98624dda17cc621184d0aae0de81cd171509eecbf89fa846f08dc1454257876627cc04f89de846f0ecc04f89e884632ebc6774219800220f2103c60b0a560706c9e96fc836341049da81b12eee23920d5c5252cf5062e21982b6824f1ea4b5540ab8a424c62033ca6d14de170c52f4045adf666e2010c5391565000e0018b2700422c840228af500ce29049e484ac80cf000c593804515ea02ac1cb8a7f00ce0e04571823b1536049c0108eff16420864591895f12c225348ec8801031626fa055c127008a2bd401093191641019e0108b2100062c9c21b80ab00cd062e01c8a6080cf019c01080451dfe2bd45908003164e086459189bf024e4a64957894d07260e5c31b8ab514fe2a6c0d59904824f000c5938021086e2c82033c003164e0084590843700cd0456418916880cf019c055c04515ea00845908a6100722532033c003164e011457a80211642019c1c983810e9a2ad4571894d02d20dcc164990480cf00844df8003164e011457a80671641024e0588d3b03263172033c437253101160108b2100062c9c10c8b23008a29fc03c89bf00ce2b8c1c593a71635019e0108b2100062c9c21b804514fe00845908003164e08645918079137e4c2452080932f720ae40338a9b03ca077c30692911e2a3b8464a88e7156a1df431a886b2ec225b41df8b19164a2b3406b86ff2aea051c77e4093808a29fc0108b2100062c9c10c8b2300f226fc9848a4103be183458f8ec50e463c541df8ab52ec2196c5924067808a29fc0108b2100062c9c10c8b2300f226fc306863726ca439ca5f822f15c6545c76240598742076c294860d192a1df48ce4045854a29840018b2700422c8410c89bf16460a6454d9329163500860108337107a086402282b700062c9c0338a4115ea4bac4448911110e46a41cc8045137e024c010833704322c8c3d386570d46179c3a98b1f0e4a01645714045808a119c583409380062c9c03384271481008658d8003164e019c520802115ea4bac447881b073214bc0498b1f0a9e154425081888127000c5938067148214bc0108af525d6221c8d4888f1036011458384672ef626fc10c809303162b8c02c82b68127000c5938067148214bc0108af525d62224488888723520e641d58045160e036c23389bf0f860864591809914fe016457187250eaa431400f95350155007e35187a7003d016610c8b232a2e55cc08a402180ce29040228b0701b6119cbbd89bf04322c8c0018b270f4e257c4b08459239a2c64284863501864e7c53f8a6129222ad41cf883d06a20a645668a9b231e2064760885310ae46a4093805910d622e48cb8913004248840499475223d036e0338a410006184c06d8b2500ce29040228b0700062c9c10c8b2308b2119c58c89bf0c6a030c9cf8a7f14c25edc14c8acd109e2a6a06dc0671482000c58d8b27164a1aa42978045160e08645918af525d60e64b768887218a154430691a90e4a29fc57195172ae611641178a9b26822c62033cb1b01b6011458382191646019c13d81c080cf019c57a8a61008a2c1c0018b27066e00e4b8f8fd3320a020c4df87c30d7e3a1c9f98def2f8620242848b1f22821ae42f341c184322c8c0338af5008a2c1c23389bf03ba57444ce888f100622e422c8b19018611241ee93f881b7019c57a83ab008a2c1c10c8b2300062c9c3d386a30d522c943e18467137e11640ee8b190c6a020cae8899d2dee221c00fc5bb003e095a041c3370cad019e0018b271636019c35786a9156a5d845924067808a2c1c22c8b190006019c54d829914fe08645918b270f4e1834684891512222c6cbb996c1163d019e0228b0708ce26fc0608219164618dc13e8045160e29840018b270f4e116458c80672d822c7c391883d066e0d44566918f0412215c8d4944710e222e448986d7163a2b4c8c883dd0b760ea42ab4067808a2c1c22c8219164618dc13e8b1b14c22c94988884f123a2b3445c8ad307ba13249d48b1c808b011457a806700062c9c06d829b15362984041839307020e6455a8ae314825cbc0b4984d015e5f3c2308b19297a08c490b891d184622e47e78b1c81070864591806701b6298414d8a9b0c6e011457a80830b8e4acc962891f1482224401c952c81b7011457a8067080608645918003164e1e9c4df81dd01b629840378063056a3f4cc8285c724c22c6406b864f03563dd4af287d28357) (ReplayFast.packedGroup 6 0xe2638383130e1a0e24a8042df86260b7a1c4c7070e1a0c4c9788d7f00be466c0dd938a84f31c1c18981830206174c182962a83070c4c2c998152a720c141898593302a177ca9c870d053e530c398828282071c1c1898593020609e40c192ab302a017c8c58333053207343e94183a306060a13cd207052656fa0e3c0d71bbd060e08189390ba6060c189805f038e09dc2c986952f86481c2a79764838f0c4c02f85d30306164c38386dd0e1a0cbc160829312ca5454430856c83071c1c38683130b26107c2fb8293205d048e14c83e8820709f438683130b26475c8c1884504aa09dc134829b05321bac0819707302a177c14f99230fa616ac0e381bf039a500c331829506e6048c90e82790d8a03ec25441238e1a0c4c0c183c3024613c429f4295860a50420c1c57903062faa091c53f01f613847d59079210240dc21d842082072114134829b0532460c8eb87070e1a0c4c2c985d30dba1c441c481c7039a500c14a8103024603ec83a41238ba6164c41487330e1a21843838845062609e418281f70246123c20683a88e23164c2e9884505360a6438683132efe0a4c885914f001e00644148861083e43ac33d8733092e1c421b1cf4b1e920d8c7fa4711a3ae460c422827704d2164c1018711060a1c4cb8699048e271934c85849d2bba41241b190688e230c4c2dd871087130c4c2c985bb0a0a0a5c9d2920733021a4c34a83890e234d6c0e846eb80de3b94a09803112364c4ccc046dd8d7a481c41646d9af82582a271d5a7126a5322189c31318fa1c442c984e30d9e584ca6285dd08ca169a271c31318fa1c442c984e30da21b648e68465187d1b6618987110b26138c36885a70daf19fc34444e398fa1c4434986c10dae1c4443a43138e2231f42c986d908ca30b463e86d908ca1c442c995770f7a0c4c1ae8c3f2d4e138a36ccc7d081a1c446d345a78b265c5cb8080730c721b042d585a7055264ca36bd7d106b501ce2c99613298a01cc2ee46b98ec61b3a35bc0c30c6a468c9724411a7361042356d6f12e3d1a8631b87ad0cc11a6e09a8f308d1b333c24c81170fe10af614d82bc8d0b0f9c572837f14890cc608883308d074c5c001467d8c16000a33dd88723f518a6320854d0c523f5233bc583123a342231dc1b10c7519d63d48525276d19cec0987711f726522336c03914d919a609f906b1fdd188604d80028c370304a4741af98f206bc80345f5a2da330a2aad6ef2c3d0bc639f82f080e719f403942bd84da543cc09426d8aaa5b8c2d682bd04da0ada2aac7b90c360ac42aa85f5124617cc37388f908e1155630d82b10e361d6c2aa461b8c36188462d465f8cb231a213fc07700a609fa32cc67f00ee1ee433c86590e29196ebb580028cb301dc69b4649827e5d4c7f743f787ee1412312c5c72fcd17be5858a6500b6270a03fc5ef00fe3ef22ccc7c50b310036339800c8c2b344cae645ef80fe21da2d1c59b060a54fa2ceca3d24ba28c22c4c1c7037e25aa26cc275056d115e1a8883c836314a40d8442983b21444a6a43ffab062224423839525750ff637185770afa1c5c4169831294a5b921d6c42908e50d96088862486431b8c35042d5801e005c108930e8473467c3df876a835b1674c85413b94962bac1c68b58820f0ff401882a5053209d477285cb123645a4021804107fe13a40008239079615dc08390710642001c1b88d1105ba47f40fa965b089a401c4b18be0820f172c1fe82a507fe00c426c84e90aee15d41e5823902fa162400091690082010c48d92191dca09a413a8299020e0d6caed92a30c2a0ed43b5813b035907d60a09926835b11cc0d68457176a19220d6c47308ae43dc5cc83168277246c8e6813b0bdd041e15c891b21ae27b49d495ad0dae1e3c3cb8d3706ea041c16a81ad0ace04ec8b3992712c638d20d6c1ad06c642a20d6c3ad20860d9474a8e7f1d6618dc0d691e2820f435c32c810720a649c473f85c515dd041e2f590a9217240b47a8881707a2168c08381f48cb3246c2b3813b22ce649c4b18daa8ae3315c68f8d8087ff0ff4152891b04d20ffcc3d950f32b21f14a638f05233606ec1bc886524660c421ffc3fd054a01bc772857108260ffc86a457187fa0a9414c8cdd2fe907d60fa868d219507d60fa85710cb21f647e68ebb1fa1196682781f5104a210ca1890a887fb56042998ee507fa435230ed5ab22263ac21fec71b21220ff430e45bf800216fc0079916863714c4be040b3a41a02cc9d1428b8dce589a13dc227044a0c6a11bc28b046e09ea28bc5171dd519069e48659201508c63ca82308b335c6c38e44958b32125225cd1f7098d0f26c3f8a9e875f0d2c2e295b507921dfc894418b897219040c587bf03ca196c3f68509097219049b983af0972142491f81a28cb7142425c864126e609dc1d7c77100ee5fd20c5c4b90c824dcc284865b19161434644872f03164dcc13b81650ee25b644f897f48317062cb2e83ae8cb712e432093730a12147c2898c930e5e5fd403b99368c8329c42958a64897328c42968a6487df224491c4239879a263205ed2eb2b8e4b7a056c82f0e621c7c3209134814f03f41f780a7017a03f4151846704ee1534bfa95af13ca5de42e28c0d1a3a3dcc9cd80011b91029e11c80ad014e02f4a53423981fa08e205ec0f901fa02f41f7c05f05ff00041af40bd8546))) (q (ReplayFast.packedGroup 6 0x31c77442d782ca5ba20facb17147e2bcc4d48b1083d7031cb6241739cc64b745ac41718c6a18dc699412194c64d1452a41139dd20194bfa40c7818e0f4c2c840c7818e05c40b98113320a5c7c74380c708ce05c4c8282a305ad044e0b9817105ea368c151846703ea081407e8461018e178c089812103d615e42cf8999224e570c1c4860b1a1d0bd6151846703ea031c16bc1570bc5087e2e185c714dd07d60b98121018e119c0b8846101fa33644f385e1125505ce00180fd018e04840b9840b1ed905ce06380fd01f2048416b908c8243000c26e812082af3a1c374800d27e904860b981570ac6031c09081f50ae615ec372855b001a1c720fac467018e05c41518f371d0e4872090c0ef02e6055c2b18467018e03e40f58461054657349e0801700e213ac79b8b0b0e3604849ad417382ae158c233817107a6031c07c81eb08c203f41518173189e57347b693c12042178c10f908d2036089452f417388ce031c23089e7275259ba0abc17108ce03e406381eb0af2641c163413da6fe1b3ca8e842c818f0fa406381eb0af21f0c2338171093604aa063c2a308c20f4c1f487c3018e1fac0f5841e802f4f04810842f217a18140e98017003a055a063c1eb07d215e43e1816101f2119c23080fd018e000c585813d093e1c2c0b993c11f7d04f666c885d07f6652427a83f90a95031e0f583e908ce05c417a8011002e0074063813d1df20f0a09ec2a3062608148b681f5069e04f217ac16101f2119c23082a305ea0c4cc918431000610865b48ced2db50bd61f487c302c20f4c07c846702e2118407e82a300022f64cb48cd9168a2be48eb977526e60bd4b868b751fe9107e0778b7087d305c41af8b8706b90f4e14d81710d324454000802932d10f0e00099688747182c0e0411382e6044c393438994da182cae1433186620cba1bac34716650d5e538839314ad0ce629881c085af3eb420182c705ae100c1e982c685af1a6c87a42c7b27e0b1c9cd42bb81fa4e6c2cb939b327e17cc037827708b65aea158cab932862992091c02f2f3245a2084c33902120a6409182bb1ce1042619c812325560aec83d812306720aec084412386720aec2ec8123056209dc3e2800d05ae3c1441e950f0c4e0d8a091c1230673058400683571f7217641a9835105ae0014c3e81a505520b5c006833901bd0b7e16f998a86c71fc406f435780520d4c1a882d7001a0d5c0d2987c86af095403c92ab06a6058416b800d0dee0eec13480df0c5623fc19c80211ece3e142c787490d0e1acc49488830746129c1b1433991fe0b7e37c907105ee3fa216bc59500da470cbed82771e0a20f401b800d225e037cb63854d09310aa625b800284df17fc9d241af827e06ba0c1ca37147a0ce451c4073b0862732028cb2b09922cca006d1d700a2060c33f800d2e0a1a241e1807283070c4c0c1918309090146028800d313a0144182826e80a30034039800d0b2619fc2ee8313079e16a4b0e82a905ae20f40df868900a200442d3820280a3003433f86890b265874028890d08e50b5e189938e851f182c2928ee084df19fc00683130b2611120c1c2770cfe0034c08826f2e6902860508a60801b19fc006414dadde20b2081cb17161e161c579400d862616ec08182df029a0034152883d051e060c5358ad7318227245aa8aa5067618dc55f89370d8a46a45ac89130f4e464214fc6370182122a0c1c313001a20f408182df054a0a7c0c183570ba6005406f8ee905ae5c2a1abc00d053e66820c1c70d001a0c4c8cd81bf0376075441e810305be3c1415287070b2616ec2bd8923324617dc9c5835703062e44b8585090199060e0c185092ab5060e066897103050d5e3238dde853f1c340068313233606f4383859330ae4494260428f8e1a0034189919b037a06ec41e810305be3c14152814d22761c1c14786c501be0a7ccc0938b06ae103426043579dd25c2c16b8a4b15d62d641c698c120310b5e26289c516964ca4550429f8b26177cc2b8294851f0c4c386800d233606f441e8593051e177cc2b80df052b0d5c35d428f8ba60c4c006883d02060b7c78282a50b7604fc06f8b8f0c9219a47f7862f094a54c4b2341839b9e03344b789cb149a2d7431d8aec819b6484a97400d82060ad40c1800d0e1a174c3c8841f2e4a119c16f814d051e0334c82428f84ee0c4c147418382060b7c15a800d030609dc00187070e1a0c4c07c845d12ea5732147c00304f303e4ae6418382060ad40068467029a1c1c3868da3320a1b14cc085f7019b0b7c13b82b501f224fc8eb96b4801b060c08182b501fa053438685932af2177c14f9923001a16ac13c872f019a487489399050952570c07d860b0cd90336386829f029a040c15a81830b2655e42ef992304f216ac00680fd0e0e0c4c14a80cd09e203e414740cdacca151cbe997b109ee033213cc5ab01fa1c1c38683130a7e0f0c36296650752368c798854683071c342c981830bbe0a7c398827905050a561898f3084f3040c16f826904f10a3e90e95cd160d09e62c981830bbe040c15a80fd05be09e40fb85bc84f3164c0c1870d2af2053414a418382060ad40a682df0b26174cc4382d71052060c18290fc83070dd422e828e829b040c16f87070e1a0c4c0c185d32c561a54be1827907120ad422e814d2716071480a8968829b2db46bf814d0665) (q (ReplayFast.packedGroup 6 0x28da0b8c13f1fde0556b238b3a828b03bc01c812081ef000c01c80f701de048601b85f881ef03dc03c8a7b05462c04307802509ba00e406383e7286e5afc03b862a81ef01e453d82a31602183c26e9004804b009400140dd85e6354a045d5eb167500968808039028a009426e808b041d009603c8039004a0cdc0638ca501f213742dd808b22564df4ad0408b804a01e401c8355018e037422e914b01150376c8d846c811701e401c835505460e9c07780fd08ba105406e82fd011632e4087826e81bb0a8c1d38079007216bc07b40af880604d466c402589ba0a8c06380af19d60092057c0dd015e048407c8f0a824301e406e80c730a202bc06394f303c601e401c80ef03a605541aa40af854601e42a084dd007211a407c8fbb013e02bc5e540dd866e00e44c780dd19560cdc4c782a3198662c459e40dd8546260a053c079313900e600080fd00be029c01c86c5018e5b1401c8305014e031cb7886c501fa117406e84152f5217ec495819b2fe903760068038819b03e416340398002029c07e910101ba096c26e8771019a00e47b6908d0242406c11280c72fe9048607e97a9082900e6284845d09ba07e412a8039018e029cb7896b3054616ec34485dd024203e406382a32b9a2c8c258899d129a05c2090c42d09d63b24b8b40cd814e096c26e87710a12117488081f901ba00e406396f12d6624ac13a86ad019a103424093a906063fda066c2a31836031c6cb91d911c622c407e80cd0242258c68986ff14dd04861518c1b082e0a6c13885c5024109c6537907f268a349a066c29b0199096e88081eb01bb029c1fe859f01b9090607c974e821b183c1ec40dd9d16029e01c810d01ba01e4120825b014e0a6c5bc80c72d662d8431b941f1481037608682f500f231ac01c80dd18aa09c206ec2a5021a01e417a8c6b0482029c06e894d0a4e31fa06ec33701ba449a17ac2410a5212b403c810d14b90a96086913f048109c608682410072031c5b79318821b029c14d810c84cb59dc6f8410d848200e406382a304b61ecc086826500f25acc1388437129a223448c82a5075e5f2c174874715550a960638c0c84e31ecc06396b32cae09c2132c10d0482029c01c82a504ca595c01c824104b6043405382a504ca031cb5987b304e315844748919152e0ba458142658696612cc6b9318821b090401c8265021a2aac9838a34821b0434132825b066e00e406380792d660904053863700064f24a0f92af2a5e4c6489386030b8e507437486ed2bbe0b4cb41942d162e588424b81c501f21174138850284cb00e406380792d66096c12082650c6e2c1416bd41f0005099603c8a96821b090412d8265129a043422e8039018e01e4b5982d71a5234947d88d2285af090412d8265129a1ecc01c80c700f25acc2b088e91232238c45891a9021a117426e84030dee03f48c880f90006170431b941f3226375c20b98bf254e0b14bb542658072031c320410d8072031c03c96b304b60904132810d2cae13443128cc284cb090412d87b30072031c03c96b30ac223a448c894d04ca37143d980c72d6615844748919129a09946908637283e4b6a132d2a9152d096e12082a300f200e412d8b010546353c98c425b8546623c526424180f2031c57f80c716b2042c01c80c72d660904525800307320ce2120c67d02170a8c0638b54814f031c15180a716aa029c01c824100f2031c83196b3054633ac5908aff0f6a1f8cb7e888d0efa24640859605193262e40e04241814e00e406382a308ba01e407c96b315122c84831824119d6096c5e2862884b70704bd5853117e509066f58e5f2f56390a053c07905ae096c01c80c705465acc057805907424ed4294824111ca5e546d08847014e37349ed826510d2378a057c0c72d660a8c0578b67178e1834520941f2f7a18d44748bbf12321174b028bba815f0e5c057931885af00e403c89012f9a2c1212dca8f007228cc9da88ef11224bac03c8c1d198a28cc9da88ef11224bac474891903b60a8c545941f23ba182c31a9605198e11745c042418f364ed447291a50a524b0c12d887a821737ec66f8e211bda1072057c5251481029e1518540807300e46474053a24e0e0432640398072031c00082d6807303f406380a700a6000405780392ce6297c774810b082902be053907480a7014c01c80a7000241d2029c053014e02bc03c829b018e090426e840d0a6a044c87d85432fea3ba43c197d309d6118cc82970284830a8c07e80a714be3fcc25440c988c6000a053c0af01de078c06382a3014e0e2400685e3019248341fc824118463ba40578389001a0a8c05385e301920fe40f1920d0a1203bc063803907c60bd21fcc0012a1e4f121f1c24118460a5217ac079018e0a8c1f38b3d19863344312997681930a8c1c48053014e02bc06490fb07c603bc03c80c71e6e16ac0b3846d01a2308c17a4167818e150a064c2a301fa02bc0fb80c902ce3cda1e9c93f00050e2605380c700020c3cb4b40a780f20e2420697a9014d0e261c4805301fa02bc0fb80ef00f2078c14d80c700da1654134830327f60f4c17ac3f900720bd21fcd85102e646d4c018d6487d354e483b43d3b31a14e4626882b0a86023c275842b18790e2607e8414833703f400084b4821702bc0fb807903c6031c20697a90336042c053c001061e059438d80a685eb) (ReplayFast.packedGroup 6 0x1ba4379966e84f30a542af93cd04f2151a14ac55f2d8a1ba414a833706d90a5658b894d0a42600c2af8df484ff1f0438e8f6b0baa17443358733105109e632c867f0dce44cca89866f066e27c44a6872f2cda60a42858bd481df03bc07240ff827e03fa138c00d319907661af8164836b009423b40bd83b206d405e839908764c7a120c02508e1086e28284b284170de41b983053015019e9318a5e808b011403341f5804a0aba05bc7ad043502962c280b705464864ac680a5279e03b433c845b03ea573415d914b085e14245c4848309d64d6c66441f581da27940dbc681279e104c076925323690296052867f0cde1a042c28112816f000c10580a5279e104c0db80b702ca0a9c07682a300aa486414e8ce103ea090421885752595090633c95cd210e5e345ca420b814a4f3c2099956836f0a9c3378681022762746d191fb1e1d02de22d93ce814b161408982ad05464f3c0db921912363b948898585014a24ac33c845b022603b40188609016e452ca6941b7836e0296089858501da0a8c33c87c1014a4f3c2ec845b24a60df438d86a32b365c540b99851236a082c1cb94bd08c5082e0b99851236a18441cb97e92ade1c945754113822607ae151923a836f03b4b8b4113a79e0a8c2e6845b008609d414e85cb04d2246c0b281b703f200c42c280ed0cf207ac3e0925312d2188cc13871b290e516c8eb841702264d6ca4641138b96017408941eb81da0a8c02a81eb03ea017493841f59d6632f461b861b1d2907ae151921901da19e416197872c721304246892b0f1e63ec21784eb058e27920dbc413279d060635d82950996151a0bbc63d11ad059e9998dfe81db0a8c0764155aa2e4f142a440e981d24bc20a2c6b9025f4dfc625412181364dba085c1d912b503f61d881b681f31494b56812681df03040618d2c8197017c15185852465031e00e8011271208f415b40a7804a0ad201cd6f51f09009601c80cb004a029c0638d2a80f33a141df403981de00e403c80a7021623c40ba80cb001a03e426e80c701fa04846ae8cd9135611b42a49546824303e4053807909ba00e4063845d03c648544d5410b8196003405380c701fa042cc69820a8217032c00680fd2ce6009401c97a9082a475c07fc0bb1fe903be065800d004a029c03c8039018e03f407797a9082a3364ca681f481df03fc07781d30196003401280a700f200e406380fd04d2166c085812111e2634c633412186e60de4366831f23f5042e01280ff01de09a406580a700f200e41aa8c6d1b460dcc4789074819700e4077812101961fc407c80a7018e5ad2065c0ff01f2029c03c8039018e0a8c59e8cc3056218dc1f38cd10216032c4ce410b997e4a1c6a840cb804a00e4158810b309a032a085c3e700720ac406585bb05462cf4661863700720ac405380fd025e54b444788b90216117420a800307ba182c9868e50821716ec0858025053603fc07780a700f200e407e82a318e21c6c1aa8f1316e221f42be816b14323364a71410b821603fc07c921f099e029c0b3410b80f245b401c82b1014e354406540f78afa16b4a9e40cd91e23fd2065c039027e029c03c80c71fea190408540a7804a00e406698d1019a029c38487b909ba03f406585f7002a03dc3b7872f1bce3be207bc75d090e139421a40cb814e01dc01c813f019a032c19b8079018e0514284815501ee3fd42a297b9295105560aa894d286d0516053807700721ee403c84dd0ede1cc407c893f29520c5a085c155112650da066c03900f2042cc4e802502ca01e401c80c702e206540a2894d0a1203320a2c0390455042e053802502ca01e401c80c701fa03e407780ff0536003476e80dd827e1af43dc86e90dce368c0bb8b711fde05c40ca935b1dd225345228181078d029e26e80dd0066031c9e580dd0072029a06ec0dd0216117426e80c731fe1ee4b62410b8216009403c84dd007205143b8961f0a124f042798165129a06520f1c42d085e15d4b4d4145800601e401c814509ba0d7c0128d570f72031c08580f901de03fc14d8241129a587cbb883711a2a0484aa7414589ba09e403c80c7004a059408584dd0ee24f2c284894d0961042e01c80c701ba05c403c80c70072037426e835f1aae317c0aa868e81ef137407c970c81bb009426e803902ca09fcc68402598de000c06e802509ba1dc4085814501ee037406381e31f2a2cea0f1c0dd004a01e401c82a306aa0d7c1d387b90dd209f407585f48217051407b80dd09ba031c07c970d2dae258a07bc0f722fa263c446891901ba03dc01280c705462cf4661863713365b3c66040dd80f2031c01280dd00ee00e409f80f7021605541798ff48217000c01280dd00ee03dc08585e7263252c40cdc51f1489042e001802501ba01dc01c80f7146e01dc293819a81bb037406389e481bb09c407b82a301ba042c4a681e30a4e293206ec27103d6117407b80c7054a0374a96888d12320bd430797390cba39742e28c8285eb031c54440dd854a09c40f5845d018e2a2407b80790072031c151860f071e34e406e42f38bce2e82152c27103d6117407b802500f2137401c894d0482149c0f182a528862df20f1c4dd04e203dc4a682410a1207ac22e81e323590a960f08a332f56290a138c0f7004a01e401c80c70066453463d82b32962179c159825b872a29d20cdca752f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x11641f38af3049a0fce26a8b0285f32bcc1b786030bf509362b28a3d0a762bf40af800306de026c098845907ce1b9c12683f308a20be430d424d8dce0dbc25d8065106a051c1268a968c3704d42288453090e2b2c8b68c35084118261b7860b013617ee9af8a5c88f72004948436d88f60db22eec4ad0bb917e633c816104d917de1ed8679048115a62b485e18bc215522b4c6790ad117860b0883c8427084c053456984ee06e2200d3b91f69026612b8a4119de026420045558cf206d41edc6791f2e09dc33c816107b606e22a1c6e72bf5130e90380a6894b0a5c0534307860e130a18ec77524110b861a485c526221dfcb51414d8a9664342a1401580de00540a6875d0d861af44f8864b0481053669b9183226500569b99467295e43a4252853b0f7a00546ab87270922053438c871b30fa45b437482db0ad105369b9883d0bc1005641e875d26e6519c25287bd00de01c400a85f704821af43618555029a0c741708cd88bef4dcca67806f01fe09045cb85550a9d17d66ae80fe8bdf0a4c05345b9adb216e22f1d4372a4a3fd22f0cb9701fd0a8e03b937e80e70a8c039427980c60d6a012c02504f103be01280ee818f009406345df804a58621d6c0250759012e012804a804300940104589804a16221fbc02507ed136601284d88bbb0094324426d804a09b22ecc0250cbd125601284948bab0094cad45d1804a18b20a1c0250285095e01282568b9b009430f45af804a57822d6c02519b90f6e01283da846f009411b41d1804a07422d3c0252acd1226012848884970094125459f804a318a22ac02508a9165e01285ee8b2300943e74131804a04c22c7c0250fad01a601280688b0b00943e9417d804a05f22b6c0251445158e0128fe68a930094b664547804a424a2a0c0252e4d0c36012830c8a7f00945dc4539804a5e7a29ac0252b35140e012954c89ef009446944f5804a3002279c02532b9138601286c689bf009486d44dd804a373a267c02524bd132e0128c74899300944fc4073804a01ca260c025240112de012975289670094980412d804a04b2258c0252d2112b6012969289530094a3944a5804a519224fc0252909126e012955883df00940f74493804a270a246c0251395122e01289fc890b00944fb4481804a27fa23bc025136911ce01289e888e300944d8446d804a27aa234c0251371119e01289f488cb00944e04461804a280222ec025139d11160128a10886f00944ed4435804a28a2216c025144d107e0128a02883b00945044401804a286a1fec025135d0fee01289b287f300944e943e3804a27221ecc02513890efe01289b6872b00944e6438f804a26b21c4c02513ad0dbe01289ba86db0094502434f804a11ca19cc02514150cd601289c6863f00945034319b0c2100217ed0a5044e3dc215bc689056d0bd60fc82b7968e2f8a15acab7148604a459442afa2262dc424985810aee61d20d6c1ad24f909c660b8b5e827b09c439340dbae2e59bc26f802501b61164039868b05360a8c157936116e634bc9b08b730aca5734187813c855f3fbc9ad84a5290e440c349908b0026007429e949926390a8e67d8b3d0e6a2ca214dc83d2e2d01ce03989c2852b0b8c9be427984d25fe20dcc025056d067e2438ca3127d05ae422805f01da029433c929281df095c36383b3013e0d2c4ea40cb81960a9c42240cb854e19e445a87bb0546032c07796e10b4a34dc0b5805f0062246c90c8ee5261e21920b5c00101df0a9c1508679116a624c395872d19d212e41ad833501b75c5c232966e81970a9c89580ca815b0d14c4d406f838601bc05281b880df0a8ca328ebd0386131a031c06308be2c240568063107a0d4419b80db015a018c41e834d156601bc153845f0542009452f87c7025a03bc112816b0cfe42920b5c39d0736257458b40ef804a26f404e8a99254e3aac42b841910062c3c07781d71bde28fa037c83d004a01bc22f8679054e07f40e181ff002260b4bb54167804a01bc263410383ce05ac29e81032762067a081c1a1033e50ac3b9869680c7040c0128063066e39c2081c2a70159018e0318af302ce040c2c293d722b21f24150866f066a5fcc8b9969482cf040c1a88584820702b415380ad2d8a0d441be87c9004a040c0968483054219bc7878da506de5faa081c0ad2d8a0d44012806f06fa23dc79e40ad95e6018e13c8b11077600940818131052a0cdc22f82a500c60ad40569111111a0f04a648d5d069e2c52056c29b147d018e152845f077600940818131052a0cdc0b386e9069e28fc05683c1111e200c157829b00c50abe69e82ae815b19e40568b9682cf040c51f8295066e117c15281670cf24cdc17a851b161d059e012806302ce37ca17ac29507760d7c1528025020604c419b82f50db20dfc57042f58f8e19e4aea934f03760bce24d966e8577026c5e8410384f22c4414a83bb05fe0a5419b845f26e60a9415a834f02050ad601280631be61f74700410386fa07749b983bb162e2acc58583930d5e14ac9c08102854b00944de429584f2009414a8b11137a00943d8845f07761bdcc8382b50632018c3d883bb0dee641c18c802519ce027409681dd299219e433f829d14be0c6458482a515310ad622f80c316110abe8ff8df2854b221c8d4888f11724a9c9a28225082e404484b429b82422c2214acb1506da) (q (ReplayFast.packedGroup 6 0x20a43b3834f0a760d3c41e8565002e01a4a2d403582161d744f8805f0d861ee43d0971b0dce1b9441480fd01b21d9c362807708b21514212825901fe549c280850707da06ec0b7919b006a037207fd487002603fa085c6c30eba1ee43d0971b0dce27c478780fd00ee103c085834f0a8a549c2fe9486821714ec41e997b014e122412c860532e903fe22c8545062e132c212846281fb1d7412096ef10520364362807701fe4aacb3940e586da0c7a06cc0e50d861af406c86c50c7e03f4903806f00ee28dc23b8ac1157e2a449df8a5681fb039435e86c301b218fc32586c500ee14ec51b847715822adc00182151579039607286bd0d86036431f84c281cb1af436180d90c7e192c1a780e501b204244f686bd0d86481c36287971c2201dc09f864b0ece1ee40f6853b002e042c52081c32e1a0bacb4640e58d7a1b1436180d90f2e042470889ed00ee04fc903864b00de1ee407281ed0a76005c07e810b823a0b74ac785af11e903f631f92070c9609041c281290eba03f476784e51d9e3be4007996481fb16c43cb8767038603f4b8685711fc103f694d97a52445039606c86bd0d8618fc325834e81b31d7403786c500ee1ee43d089f10dce036441e813f01fa3fbc0e5812901c903f63ae89f101b220f43dc87a10dce3c3c03786c30d8a01dc0e580e507360e14b8a82131dd20cec56340e59496131452340d98eba1ee43d086e701fa1b0cb8d86c51e1e1af43a285ff2392440c10980e501b227c4037807726b6060c12d8ab081fb03643ae87b90f421b9c03786c500ee2e7407e84c518bd03f6362875d0f721e8437380e5105227c4037853b2206044c9ad40e58d8a01dc09f40d98d861d743dc86c500ee03642f382130a3503663ae87b913e23c3c36186c500ee0364109819503060e1456f40d98d861d743dc87a12e361b9c4f88f0f00de1af4362807716fa1d1411785ff0492472406c839b0306065206cca33193e588c236859f1962332c66680c10296057c0e780fd11aa4b3a037c15d0d8a01bc07286c30f7227c4787810b00ee03641bd82130bcd057603787b901ca27c478780df0d8a01dc16d819481cb1b0c35e864b0bee01bc3dc932501be1af436192070c7e2cf454f864b0c5e01dc37b873f033e0b9c07296b316764c642b682892b8a22ec3d995312c924abc8d38dd3259248842c5932b0bd2539c483861681cb0b9c0cf80df0d7a1b0c903863f167a2a7c32582b9083e374c0eb80c1065e039495087fb02ba057c4588d9d1bb24b2429d8ca0865f037c15c841f0c420b9a15cc19f0d8a01dc15c813f096e3fd215cc2e7033e1af4361863f167a4b5c15c888e85cf067c06f86bd0d8618fc59e864b00ee10dc5e08bed09ea07743da87e30352223c45c92c90876000a0cfc077033e2912121c8010ac1067e06f86bd0d86481c31f8b3d153e1b1432585f7021601dc1c8839b131254944c5841f1ba6090c0cf8b3a8487107c99b80031bb208569c1812084273c3c3d083b504865c6a0cfc8012c91042e3628ab880df037c36280770e621cbc0cf8b9b091634fc6a682131aea01bc59e87b50216223c40d982506fe05749ff80028427037c362819f1a9a01dc5cd87311a7e0dfc3978d730916144494c419f8e62037c3628077033e0deca92419f81be01dc0cf821310f21cbc10a841f1bb64f945e082b9af82000a10ac0df00ee067c439888704265acc96698090781084e0cf8873110e1cc406f86c500ee01bc0988215167a0dec969419f8d86467c396872f0e621d7439080df0d8a01dc3dc819f167608541bd8ae50aa20da415c806f15a2159c0de8213311501be3dc806e833f1cc43628077033e085609f85e2833f1b1403b96750d86467c39787310e421e3c3dc87b706f6067c19b83c5111e23ac10a84291671085603b8a44833f04fc7fa8ae506d2154456882b905ce0cbc1988215187501be037875b0f221e3c22f819f00050dee1bd8391176115462a893af17f9146e1bd83911475042e5cd810b1a7d06fe25c83a6828706fc0a140bd8a3602f2090c1d7024108e62f082388c130f6c7dc460387b650f2151c2a31dad071e32781c68bf719e4c7445f38bc2207a276c1f709d902e60b080b8800b0584002458f8c3215069b985548a5b4aac2c740858be60212135c5410371094e135825289770004a4f446f8aaa63fa1f9d02730e9093e12787f0875350643c642f9b07a40ba126c80f0b5e2e3208fc45d00b629c200cc24d05f21b9c3e1871d07ce000c4c6801927e628f429683151efd006617c855708061b9c3e1871d07ce000c4c68cd902c21594057820f00321b7c0e289810eba2c14025810106fa5f8c08dc60b1601012e205976a80331b9c4d28e892d2a007400c811f023655844c084532c9e012c24391e90e720904bc58c8d05060a7494097a6862b0dbc02d8a5c85f32c0c26a83e6849b19fc2018b0104820f9c22c8af3049a1f0c1f9424d87ce116457983f300060f9c22c8af3049a4dcc582860b1bde079c9f586530dce0be41d4845108a62184565846f12460c5217cc7270aae058449c862b2db6570c22889a2849b000c22c8af305f21ef422c8af300060be4126800306de28f404d83e70a5a3f14a57960f09aa40043f88b030d8a50da17cca3d02621824582424d88b204c4001836f147a026c17c824d299e29ec3078fc8849b) (ReplayFast.packedGroup 6 0x141422581b5001a05ac3b18035025e00040fb80a718a63bb445981b72afa58e4b8b40b5801205ac3b1834f22ce013c227826f006a04bc0db80011dda029a042c009074d013e3b18195009e00240008eed02ca06e2027c009006a06543b3816b090e537c92787630eba3b4c31c81b70aca02d4027845900024aac41e80af320e574c06d404f8012159429d8035032a1d9c0b5848729be493c3b1875d1da618e412080850656013c9178414836f0024b1d834e833f00240dc41958ec600d4097816b801211340b590bc83071d8c2b292bf00f905de2f987bf0d2216e20b5c53b069d059e0048003167a39441848735086905562e1856a82970024b838c2a8257102c2d0803b1f5e173a015c0090055046e00481b4820b0e4436c40efa33e55a2076c00902362c12074c00900062d643058b5481c300241a740cba21e0cb2052c44b0835026601a924880c713fc9ee402994be004653784d514c900260148001000600a433f801106fa19e410786810cde018c12a912b03fe07f429991152e1a15dc00780132ed6012c4b1947b00120264cb392a3159e0b747c9409986fa19fc33c8011041e258c37e84a7005209e456182ef013a10b2046d82f090d018e33780630d0201f6430812f002a5dd2031c06306fa004433c867f011a4aac025807c811b00a43ac82fe80fb0414014406386fa00a433c80110d020f2c15384630fda4454b86896305ee29d2014c4c70006018c14e80a501da00a4955845b081e104c02a801106fa19e4ae6820f127e01f438184c11256365c53793a92fe2349c11181771979018e0018ee52556104c05280ed00220df433c893f00c601f6051854c80c70df433c95cd041e1c0c537825704463e62014c063005203b44f24063836e00a606580a501da00441be86792a050046014801108b6059a014c0010022190c03e844f08961f0422f845b255600a41be867900c6639404c80cb05420f2c0968a75011a0dc47b88a7f0dea58d454793fb03d10266014801108b6117c225806331ca0d52031c0110cfe112c22d92ab013233640314099854e0d5203ec011089601f4153845f08b603ba03ec01108b6117c0149278802301f400098a7054e01f400081e30132004421887372caa0d7c1aa87c10e162be4cb3409980fa0004c538ef924ae0a9c1af83550f82659a03ec07d085e22cc263407f82965de203ec4c700aa002c03f82a72296545c33c829d0cfe0264340866f2556103c05280ed0062015420b807d01d23a6c2cd886102aa502c62880e1025616e20aac1eb023b4a0c8b440e19d9a3144254968904e60382074c0a501da19e4bb89823181a1534851407d814a03b41be8679295203a4bb8807d08021534381940c81d30294a54803100aa105c74d88950b36047439785fb01d204ac1199875250610ac011412b8a1212a4b448d3d01361ff4456843e823b029407d4099814a03b41be867904fe1ba438d80a32816475c2a686410822428ca548c552ef2088c814407f8306131a014c07f00520954263867f26ae1c6a03fc11d02aa00a40ca837d0906095433c816b02564d5c052807f01323edc380846a832b00a412a84b88053055408e825506fa19e42998001005207fc0fe8575002210c422d844b089e62ac03195850ac5055608e825506fa19e433f81550a66000488a81ff03fa15d4008843108b6117c22598ab04f25e740c0415584aa059c22d815503075ae42ba88b30861055612a82a1037e04ae12a8c86823b095404682a12296116c12a920b29ee1cec22f96b128be1a0433f816701de27c4cb3812a81df59ac1ae409984aa1384077971d013104160318354817f02fc073407590fe4562020cab706ea2bda01fc3b9221500b62f082550a0500ae08480a680173db4005881104ea3b1c01684d904360e9a005cf6d25560f6c847840f210a0f447d68ee5203607c401f800b008240e403a91d71d3641d47f7905900560412020c47d00173eb495583db211e104c84690910e361bf4005803104d222cc10080990aea02941288231116a06e2005d2ab0826423484886fd0e363b947d683db081e42140189169116617f4020800b0a8e0262005d091211e000c00590892b9a0b1c2b784eb2afa10bc2bd85750b02116422d80250406125ca6b811d04720c440aa944c82df5c04afd415d84ea00b426c4129825220f40da414b8cae089c1634129a556108a08ec34d1d6a1744150998c82271e942e281130efe1df4496870482271e943308917122a24bc488831c814700d438d404b8096083a030c7ff0ff621ac8d48474804f17ac03a802700c225543f287e91072209c05182bf1f21042e19493f481ff030c42840fd802a2b0a06ec77f1339036602d848c802b00d400a80d9048a180c136981f021206e415e80a681b3000400a40779ba201be2cb8f70802b00d400a83db0ce5005600a80350bb21ee42374015806a52ec2fc877130261cb400a92ab0e561cc4b0f85d9027e543c9518ce90212029c1aa95e52ebe031c127856f0b2e196a00ad18d002900d636186c5040600dc009803500de1ee42b4876f25da006a01ac6bd0d861b143ae80350c7e27c4a0984c6806b03f401a807708263b3c64b40778d7a1b0c01a920701b21b1403b80dd062642947b880a7027e27b47fa85b12e12056206ec00d192d00d601a87b90d861d744f887a12e36))) (q (ReplayFast.packedGroup 6 0x1cc18983370146103422c9373096e0afc06586070b7614ec2b287bd026250dc4ce87350c5e18dc1e480bb22da2ca205dd695173e2b2c4878359019e004c2a140a3a6e60afc03985bb019614ec2b287bd028a028c41a83c90c6e02ec19b810502622674a1b410582124eaa05dd373057e032c0a285650a761ef40518835079218dcb4a845500e616ec8af883d057e04c4a1b8015220e2672051d373096e032c30380730a120054a5b916d2c36028a057c0152c35028ec3e83e715722914098810480e705bc9b980a30176181c03981c3015e04d605d8569041a012a057c0cb041a02ba051c0cb0ad205bc03981c3028a15943de8003002a59bcb86804f026a05ac2278d37216501ce0b780a300e63fbc0ac817d907a46ba0acc16f00e63fbc06580a30a124dcc0ac8ac3107a177415982ef16061ed41c8991d2e8505660b780731fde028c41e8a592c2e0bba039c0cb014614249b9860700e620f4a1b4073857e01cc05d85c3096e127c0ac95d1133a1354447877f15722914be082f709c5056626a961a80834dcc41e85dd08b2032c29d8159158601cc7f791af056601041c881871bc905669b9883d0bba1164065853b02b23fbc8d782b30082061c57e8347157905669b9883d02620afca1b87ad075e05620bbc2bf0e6a0ad20b7c003002a15a49b9810710be15a4b86820f057e01cc2e28158823b002c955411588a259f2083c0cb009e05ac69b803c8197041c00a87bd28fe000441e80cb014d041e06585e1014d032e08382770195041e06582750ee21ef43b7872d022a18e4083883d002a4dcc8eb8305082219544954115802a1ef4a3f4107802a1ef40b0800128fd032e8e6819e80e75984561405d8576111202ad373045500c636795ef21c5006e2e28c9c8017006c0398ecf00aa002a00dc0731d9e017400d80311dca047200dc0cb003601cc76780551e9a20f414c80630e0603c41a1832d14aa0a7c1fe40f183720efc14f8a9280c7471c535405d9d3601ca00dc0cb04ea01cc2cd8ecf006201548eb8895020e20f400682991dca172c459806300364f0c08a401b80e63b3c065810705323b9400d8f0500ba29ba00dc0731d9e041c41e854d006201cc767859b019609d48eb8895020e003414c8ee50b9622cc0318269107a0f6c02a801b022a1664078945a822b2d5c0f8839511762aa200dc03100e63b3c2cd91d7020e172c459883d00361b2cb8b401b8a86037c881801a80c720f41ed8509034605dc9ee8509181a1afc2cc91fb0a8603c4031410780e6032c0188ecf0b1222542cd8ee504d2029c0068279274a0fcc27c40f1884a0382065d35700e701cc08a8533020e56041ed90e5024603c4065840104ba608a083c10700e614ccac0871b00aa05bc5378ee50246002c352822324d105be03981158a6600c410085751dca22cc2fe9169033e0214939854700860794c71410780e614ccac0871b00620f6c02a8cff010a067cb5c883d0aea041c77681e50f1204547728c46820f39b421683311806169c0d88d071cea1424b198e6681973fbc380900680e700c4083858901963b9403980df30f609e2039c0311166172c0838ee504d205bc0be83111b1a58e4065829b035a0094039868a82fb17f445985cb1dca05bc01881070b12032c965857702fa0b74003930f0f2e0a6c13c417d8a2e2ae2083c0cb01be2632065c16f00621fc48b680cb09d215dc2fe84ef02f9032e134816f22da572401883db020e3b94459903d0195041e47f80550016056c8b693d90b4a4ae4cac86a51586041c883416f84ea00c477282690b9622cc2fe81f50246510487d90f3000207e40b7883d1e0a3bb43c382d082df029c13593a50f1209bc64b816f27d65c5a083c6ff020d0e6e3df949d107a11ba115d4f9045506860cf839b009e06821cdc0150b1e1efc9b985411a6e1dac070872b089664ca0d0c54126a65b642c787bf03ca58a427e81a0870b09540cf437d88ba1834118437b962e18341ae437581a6029a11fc23f27490db613e80a681b3164c0ce4009801203621b4c0090bdd0ade00482b686bb002458942f580120bd2039c00900e500960048024869f00241f440c78012031a154c00905510cee00483ac8663002459e432f80120fda196c00914d90cae0048494865300242ea41078012041a18ec0090ba10c5e0048a8a808b0024022430980121992177c0090ccd0bae00485e485cf00242d642bf801241aa15ec0090945074600481d08573002424442a780120f82150c00919590a760048b46851300242c8427f801214b2034c00900d109e6004858484e700242a4426f80123caa135c00904d509b600486d484b7002460f425980121722102c0090409095e0048c1284a300243c9424f8012592a125c0090bb5092600495ae848b0024b83424180125c1211cc0092e1508ce004865084630024246421b80122bb210ac009154d084e0048d6e8407002459841f180122d6a0f5c009181507a60048b54839f002420e41cb80122f1a0dfc009158106e60048ad8836f002452641b580122d3a0cac00912dd060e004897082cb0024580414580120902097c00916b902d60048e82809f013c05a80010305013e05a883d001205ac02780b50a761814a7b84a4814f002405340b5801202d41a7844b009e05ac3ae8035025e0514be4824a825f00241a7804f04d2) (q (ReplayFast.packedGroup 6 0x9c5bd8c42804f06fc55f929111de224401d8ab12ba24a6405d8027003e02fc06c899e81fb47ec006950e817f007c65f40bb804e007c6218299003e2ac4bee801516f500ee14c8027803e02ec654401f817629d455f801f017e2ac401d989d1299007e00f80bf156200ec0138abf002a03f42338481129a4c641c080d9090903f60138a9100762afc0df80bf156207848ec88ef1122574494c801f002a2abc06cc3372d5e08ec6d1878f0f0a1e4416982d51a8e01f41d4980b2fde621c9a485950495007e01d8abf037e02fc55881e123b223bc448801f07f24a64ae880d9002a0dda06ccb7b16c502fe14c8a91004f2afc01385090a3e142c1b680bf0be61cbc6b140bf9ac2009a01dcabf09a62b0c29080151589009e23b81bf157e1ecc0ef92912656295a00fcd951586005455f8523017e06fc0ed91d90f6603f49958c49017e2afc29181bf01fa22ec6ca81db0f664764995863711d2246449295c511c646a449b9409222253348f18ac301b21f141d888e7119202ec2d0858b007607cc439840b0256007c01383d5095503f607e8abf0a46076c0df91d911ca46940bc8481090a12dc2bf40fd88ee0d8455f85231b2a02fc0df863703b6476447489192222238c8d487b323c6533449b932b28122494a7785a10b1620ec3ea84d10b9d036655f81db037e47640bc80bb15624c6498380150992261c4c288010f3902fe06c8abf0a4605e40df8555027e02fc2a680fd1a2e0f2468c860b201103f607e8abf03b606fc29191d911ca22b405d810b020e0a64657410b8532329a083c09b0c16110a07ec0bb053211ca06ccd95158600545588abf03b606fc29191d911de22440bc80d906ee4a6206ccab125d6120205fcd9501f9015e02b80be817706fc05d8255054d02ee06c8d610175036600a99b481772afc05d929111d2246408380d91ad2005456197cb188102ee06c80bb157d041e55f80d901d602ee240801501762b0a080c1a126cd03ae948809d01b72394456844281b32afc306847701b24a4447288ad0006027422140d98e7e3582065c5c700b6429449c8f708177134c24540b980163db2057c6e10469028e13e808480ef04fc37b82f10e7e20f414c8337035e0f242e286370cfa1bdcaf79935146e245c297892f0eea05ea025c04b107901260e68049066501ce5cf933906550176010839f147d015614c82e48097047402a83530096116400c82831dae1f2c03e823305324df202ac04b08b207b43e5810901be0d4cc9c85572bb61bc4371805522da10541f291bb04990156378949532c9012e0e191cd0096115c1a9800301be04240b081ed0f96525409f96c1031e475c2ab845511861814210404b828a115c1a9800301be04240b087cb0032012c76b870900aa5c3402881350d2614dcc864055889a459c3d084f10299012e06f92ab06a605840f687cb22da00e42ab95db034a203c010844f2a9d00669b98019255a15a400c80cb26e6012c08387bd0a76015400a883d0202475c70e80c900ba52a487a842124f901762b4801901964dcc02581070f7a14ec02a8015107a040470e80c916d252a493e95cc80971ef4065853b003215a49b98055002a20f409181012756475c02584012b6e2da4709404b819600643de853b0ad201549b98123225a040470e8d3700ee52a45c1804b0842017202ad23528361cac3b540419026505200cc04100020062028d70d1f865f8a00cc0cb0aca010400c853b0a124dcc028805522da000c00a85a50592124c5728a4507ce4c1459f4055ad2a457c43e8dbb091d01460658041003214ec02885ed22d90146065883d00324dcc00a8341017241d470e8684806b0cc45418a4507fe0f9a00cc073006a20f406d892b00e6032c9b9805500320104364875d009e1d9c41e87bd00a213b442f811d0836139415c863880a34dcc0018459006a0104164805106622ca42498cfb148a1a1404d81a880a34dcc0658767006a013c29d91030006116428497e31f86024424e8cfb00a242ec20c8a4915d262f45a84073907a032c29d9373000601ccbe38035125501ce027876710be573200cc0410d821b24065875d009e00d43b3883d0f7a4dcc0a2819d0332121c001966f0de61bbc51280ef003223b4ae64019a6e6032c0018509049e5a2462784a909e6006410787b52da2170c09984db0a9e2a3202ac0cb00064dcc02787670215010606587bd00e6028c05d80550d4600d43ae80d900823fd202ac055014602ec7f780af019615a43de916d0e3203ac0ac970d02f9056606585690a764dcca57883d1c3a1244140910680ab02ec05780a3019601cc2b4853b0aca1ef49b9878f0f2e06448b68b9f1596243c3938605295e5c3402a40bb815e032c039853b0f7a0c4c8b680bb0f2e23145cf40bb819614ec03980af062645b42b485650f7a1dacb0f872b07be0724ac3840d08a63352057c0a3019601cc2b49373000602bc18980150176587c9d5803d0217217cb8640bb862634da057c0a3015e3fba051c0a30176042c0ac883d08b24dcc25b8607286e05ac0bb93f50dd20b6a0b5c4b7286e586c0bb4159801a01ca085c073021600348b6410b80e602ec0b58159107a042cc4e416ba6b63e540acc035285d02ee051845926e60afc065860700e616ec2b4853b0aca1ef419b831301760744315860f2bfa0a64195916c8177) (ReplayFast.packedGroup 6 0xa141df82c5072a0a94111803a817f01dc03d845d046201c41c784dd016211a439d817506f208bc9da88e3235258841df80bb84620fec31b83fd04120a12058d3b511ca24448d288e310e614a4392838d2b824fbc2bf91f90fea007a057c071071e4c1c1b7407b80ee0fec038838f046200641f184f70006149c8ec88e9123200541ca82e907f901de001807b08ba55cc234807700e20e3c00c84f707c6149c11891d907de23ba03dc07b015d02ae1b78131038101ee03d82a500e20e3c00185310462182c1c6826112822464058823080f708c4001860b00f60f8c038838f08b2124c23286352ae611a41c695ed015625041ca8919326a17141fe40afaae611a2055c071071e0e34249823100960dbc098820680f701c41c7930700ef0a641b740718176005422e807100f602bc249407180e202ec00a845d046201ec1f187b30532097c1fd800307fa0efc31b860b336e3612038c0ab0176005422e807b07c601c400f823108e201dc3e2808509261abc2908407098a18d41ec814f08c901de05d801508e21174038801f073a01ec03b836e817701ec08383e2816358141fe40ab80f6126c1f1407b815601ec025801900e21b3c249801f08ba0e5435582312332000c305852b21c614f419a96c908b21192055c07b0096124c1ca84d5054901ee249801908ba01c400f836f072601ec05880bb0d5e02ac19a8515218a0cdc14085de815714f400c845d00e2007c35793f3017d01ee00c845d0e4a11a439183352d8201ea03bc0ab092501c603b83e300e2117400a810680e301dc1f180712ec2041e1ca84d30925034e14c83fa80e3000c03b83e30a4a08c4305836f00e22394488875508d201ee058849280ef041c001823100321174305810b01a61f0c24980bb0a5601ec05886e708d237bc39295ed066a250c49d807702c62214439847906d64bcc36f84bf045e105cbc681391f19042e11897612f6e0a641ca83bf07fa0fec2e286370812244cc9a4107800608c4238860f020e006422e819f2ec25edc41e8395077e0ff419b86db26ea1aa4249410780060f8c2388493020e117406a836f2ec20362083c01501b3134c1ca40d5872e5fa2069c395092608c4001860b0f4e01ec05895cf08d224ec4a084d312320f8c26a82a508b2119431a99350df607ea05fc39500f608c400f84ad017e11641528155000502fe39f86cf0a7a17dc573800281770f64058846900f608c4001852b2bda250c4428949066a14f485140b1833e01ec1b78231016255cc19a851501764c641f140bb82d221bc390873f009a000c00f85690c161abc85886cf01b24312058c07b04620fec31b80af000602c48f08334816305a49c5853d04a6545a057c07b06de02ae05583e2810f05a4105407b846219f403d836f070211a40b4839708e20e4c00f800307c6148429a836f046201c4a0f898f11d201e431b833712321aa41fd865d072a08ec2dd820a80f70dbc1c08469072e11c41c9801f0462079c001860b009a0fec03d8087250e4e04b458139066a03544bb8464810f000c0b4938b046202c405780d5010e11944bb855d066902be058801f1e6605b203dc2310726007c1cb8471070211a402683fb0c6e000c30581e707561e9c77e807b016202a4bc6910f07b2111c1df86e1066a1c8c11a407b83ce0e042348efd046218dc1cb84710006182c1c9801f07561e9c9c083350e4601ec0a9815107b202bc1df407b83ce4a1cc6e830329b101360f381692ae6252c43781a704765a54167878f0f2201ec77e8297009a442cb298303060d01ee0698d47238901de11887a700f60dba038c23107c614d4bde4031873e4292013c12124524ac2010c6ab0225007e00f802707cd007e00f80271562012c5618477003206fc010803108b201c45d28d691ae20484401891d25623122038c021037e007c0138ab1009600643678ac300ee06fc038860b003e009c558804b2bde00648cc80210d9e08dca678fda80e3007c01080271562012c00c8613148100c60388ab28043007c0138ab1009600643678ac3006202ecaf4802104b24eac7c586a9158902ee00f8459004e2ac4b6081bf00962b0c00c8ac52be2000c55b96c9157900c600f81bf004e2ac40258ac3003202ec8cc845905422b14af88003156e14acb6480310a7a2af205dca75003e009c558804b00321b3c2b480711ab20dec86b4071803e009c558804b09aa2b0a013c01f00322b140df802708ee1a0c51b4027804e007c22c801f00322b14038847703ba02ec1098d5f040e35aa05dc0bb15861eac0388179004e100c23b81dd018606fc31a95332e8656d4305888f111a200c45c891925ca54dc91040bb80e2007c9f98509017606fc23b81dd0776070405f860b1fa502ee23b81dd04260e8c6af4071956e007c00c8ac50776067c00f83bb00322abc00f81e7004e02ec3e18071066e02fc0df407182d24e2c33d96af2b2a4f1403882331e1e404c2d78426817f02fc23b40bb88ee06fc05d80bf8e6a000a05dc4771586007c0ee83bb235e57c407f96c901224e0455e402794ae06fc23b801f00320774013825916f60aa495e4027803e0064154802708ee574444689192c0a2aca013c337003e0eec0ab8aac803f007c2458027014e007c06f403b86a202e2013d9b5004e00546b04027803e06fc55f929111de224401d8ab12ba2)))) (q (q (ReplayFast.packedGroup 6 0x4bc3088035036e533c99a40358066015c0f88317003204bc3088021013a00d4b6081b50a321c8c06f86a932a6025c4a140358066015c0f88317003204bc308802106120594bb7839711122444ae7833080670084019803b00ee00d4045809500e228f457f80ab00322c12038c033006a022c04a8077004200ec04c8b57149601c4055c7a70a620e8418d891d12864b4204cc033006a022c04a80770076533c01083b30032012c74c8a4f266a016204aca8914f6012c546403580ee00d4045c3bb033d01de019860b0c1e2a2400c8a8e806b008401d83b3299e00cc01a80770aaa29ac2e284491fad01de00c802100760ecc03b8a5103ae29c4013935f166a116458b407781be006474c86f7004200ec1d994cf0a561aa47ea8fdb0a961b3c0068fd70b8a1c0c7d983011f765ee494a4035807600840198a3d15fe006458289010636250c9e980348077067c03b86f70076183c010809d0116025400c809915e229c4be5891d123e213444280df0156007cbdb96c115ba415c5a986db02c61ca428984e726e902ae1c18266813300ec30780770116025400c81e5004202740598a710a12026204fc0190d9d0256042803301162d642c78b4d0aaa01dc01d860f0042027453585c52f9653a448e8b2f1006038c02d8b110342071c107408b80ee00ec3078021013a00cc04596c114d65f2c48a884712220254575838b097a098204ad517045e098a045c0770076183c045809f0a321c8c04a80df0d52654c4a089192f96298a04fc08b00ee1eb401d860f00662d345968d0914d2245c48a80df0b8a24bc488852b0d52573cca997bb0e85022e03b803b0c1e008404e803301162d3453497cb123a200c071805b08b22c3a045c51900ee00ec3078021013a00cc0458a6b01335f2c48e8097915e110a045c03b00ee1bdc307808b2eda250448c865d08b20112045c7cb007607941ce919b00f7000400f40778076183c0198021033e02140f280770e7e3a6403d8b5714de1f2c8cd96c116a2022c1c58aef02d2025459980d703a61164777804527562c5402d8f88812b1e9c3078676811700cc5ab80210196478458a863508b22cca03dc0330076067c03b87a70c1e008404e804b2ec2007c1ce826710922504045407780b2012c038c01516b101665af801916ad00ee0198a8900762a3402bc04b033d00ee0198a8900322a3c3058a532f962454488819f0f4e5b042028a870e461d3c3548a828067008401d809d12ae256404b809500b2077c0198a8f31c2182c0938079283e3b8447388e90b1a1dfc319863110d644440cf8a530b8a015c546976104be007c53b99850d4e05249284033804200ec04e8059006601c453d898f150501c602c8071004200ec04e855f002a163c5468a53150e135ca748a7d150256ac0d0951a80e3008401d809d12ae256402c81df0f6629cc31b941f151e0ab42c78a870a1a1f841218a78807702142af80e100e2183c02c802103be00ec03b83eb21d6105c0d080f90042026403d929081332394456844100f7147c5a0403b80e2016401d807b169601c4307802100b204045a1850d01b63bea03dc60f0042077c09385251e2a0354474801f15f62464bb08a672f962d2201dc077004201c402c803b0a12149428f850d00f606845a0407b8abe15540e384cd00f64d9c0b9407b96a602645a8403b8c1e00ea038c02103be01c454798e10c16036c09340778abe046a038c0590042157c070811b02020684543850d247a29cc875801507d656a454640598abe0164305860f151e0054afc40598abe00841d9811b01c2264402c8a3314e6149cb2488e5115a110420b90eb07d65c5202cc02100b2149c07540598336008401dc0db25210086038802100ee01642a2803a80b3016422e8071071e01dc27b807b04620f8c8ec88e912320ff404f836f002a0e5417480d2813f016422e807707c60eec00a80aa80b308c403b83e300e20e3c0578059013e11c203bc01908ba02bc038838f00ee11c405d839f003e0a6405883fa8177006422e80af00960e5400182310c16008419a8071071e4bdcbb684651282116448c93fd054902be0018021066a01c41c780bd06dd02ae1b7807b0982253204fc021066a124c04f845d0e4608c43d38071071e057c26e84c5103a0f6400f829901b204243e2827324a5027e00c801501b20f8a03dc021066a01c41c785110a3a0f8c00c845c80ef006422e837d04621e9c038838f0742008419a851d2766250448c804b072a5f2c1fe402180f601dc00c845d00e20e3c0018531004211c41be83a1015608c203dc07700321174038838f00060084a67847106fa3a6404f84930462012c1ca86a91fb60ff400685c51fad01de010847100e20e3c11883e309ee124c29180770006043400a83fd0b8a0e5203bc071071e0f8c01084710462016422e403b87c615542388071071e08c400194cf013e183c2938fd4804308c403d845d00ee0fec038838f00760f8c010801f01620dbc1cc80ae816308c402583952f6e0ff417484fb077d0086038838f00f611741cf803b07c608c403b83fb07fa00841b780af8cfa4bf2010c071071e0e7c118804b072a0d242028020807708c403d845d0f4e01dc1fd863700e20e3c26e93b511ce238c474892f2352246405780b108d205d439d8379045e02fc00f83fd01760b8495491910b82) (q (ReplayFast.packedGroup 6 0x1e08480a700920a4400b800703de0102024c109001a61ec0588017014e0054003804900a6020425980e100e60cbc0414081881a042405380070f8604f429f801080a70124084800d30f602c42068017014e001c029813d09be0042029c109002a067c05380fd001a61ec28480530102029c0cf80150b66597c83a4053803a253498c85b300a5012600b8109014e067c00385d30bae1ba4024834f047e5f0c166813e802f005c0038109001a61ec049c0a723064a248e28278802f001c2068109014e067c2e982912076024c008c41300be0a640038011002e038401280d7017e01cc1b28111184102fe209805f0532004407e8931002e03848758007001a00dc00a987b01061ba416a80f506760344be195230641020e00e8081320a014cbf49126802f104c02f80fd12620a64209805f001a09a4c3d80fd07b6175c3e1855b0c024fd4371845902ae001c01b8015003a02fc04180532876159481094d7002e20fc6e8842b035902fe9fa86e30f86005403985652042535c00b883f110214f460284ae8023001c2eb8d1a800f00342eb83db0b76001c084801500ae067c00e80a700d207dc07e987b081a02fcc6480c70f86055c22c855b0c02105c29c800306620044c8580c2818f042400e800300ae632459d8015017a2d04b578abb2fd1030e30592bc817f5f4c9d4806502a6091a003c00d00ae02fc2068459000e63240848015003a000c59d82b1300605ca05fc00d00ae61ec2eb80e10b9a055ca0840bd96762d049838a4481774bac447888510360e6429787230b0e06242509392816716a415580f68163031c05340af95ba2b5c9838a3881530cb40f883430371027e122826926920a5a04ec0150a99026eccb8f05329901ce163800280b30e7c17e4045a14a0bf4cd340118662378421a8e510f6a1ada004c30f003d0006000805b00210006000800904320262000c00101320074201855f008a008402c81f103ba000c039860b149e008c95e400188064aac04c801900020cdc41e8f71003a008c1db83990b3900060048403255600047b640098012100c9558f71013215a42af93ab008a3e2404e80590e92026a04ec403008a0024955801f013200649d5809d013e04ba04ec403275602649558009013a3db41af80450152006401d80af151e0a64555822d2e8d02be04f801e81571b3c7c540a9803e0064538809f8d56026e04f8f8a8013027400f80990032002402d821f14de02a400e8021023e0774355809a8153016c34f409d81320cdc41e989c81370374271405b80b60082004c00906590266201811a811f0c74b8b406b8e7e03a409380028047067c00e80ad003e008c19b892b320e2784035915f22b25a5408196c480d74aac9d592e119b1008e00e80ad003e0e14ad2892b00d604dc09c8023031a02a40c98d47221e0dd40e94023803a02b400f806b24fa24ac0118337011e43ecad991d70d19023e00e80ad003e01ac1c295a51256008c19b81f5014e04e409b927318220544887823d011e50640fc865528724702035c01d015a007c1c295a5013207dc0354099870a09d4ad2406b814e24ac19b940300d6366410882d50f2e09e2035c01d015a007cb8b8023866e0e14ad2892b22be0b2c889915927520b0c1f88d47283207dc10e81a3004601acb8c40398936157c0c096c5002a554c01c8525000500e600e894d25320cdc158990b0702577c572401d82ca000c04c802103be026c01c801d033e0274582941f0efa029c08d80e10356614407d96630515027604d8b050072026c0cf809931de00840ef860b283e3b8403c877d014e16ec35181ab0e364a8cb57897f00f5026e00a80388133007457f4039ad7e007601c801d062a2bca039c60b06cd00e600e809900724eac1368f80807302640b2801d14ba026c04c8073001a00e41f340738f86007404e8205015615e405380af244a48d427589a500e502be04e8099001a19c41f340ab813215940f380191efe000c8cc8f57099e20ca04ec01d14ba059404c809b9f02171c5794099803a4aaa039d0eb0289007600e800280a318d491091a1223d007622c816500322c1400c8099003a014452e860b2f96247403984610b060c7a039c09915fa006404c801d00a2297430597cb122a2444a7487230a32654c3548dd280a337c41328de51baa1e9c33b401d82ba006404c8051013a1f0c8cc854b08b20f9c039849909222e7c00e9193127d01ce2a58bbd0d46440c03980ab013603b47ea40ab839e0ce4072860b21bd01ce0e58bcb177e5b245e14051813a00648cc87c30132079c9f98459002e01cc0ae80ab0d4601441988de11ba65b246ec4051a3ae0142055c0990f86079c22c93f3002e006404e80ab07861c6a055d1990bae460400683e712c6129c21095232e1902763e1819f014e04f4134800106aa4ea4c30840d052601f42ab409982ca0264098801900422c1451e809b01fe116457b40998a7a29749f98def16061e8c3c2845925ce105c010816515ee171435b40978d820c9a04ac1431865022e00c811a80ef04747ac40578a2e015a038c105033d015e2d2801e80770954019403587ae0de2019c003006600d401d812f002a092201dc021006600d40f481df062e027409385250c2219d447280c1018622b410a82030882105c875811b07d608e201ac02100660c5c04e80191d32) (ReplayFast.packedGroup 6 0xec519825b00610156007807b05c6015417f80a700ea026202ac055001e01ec171833706ba0bfc2ec8b170386007405383932a5a3dc4445886700ea165c35782fb024a068c28480a880eb1f0c0a299690c9e01f202ac07b05fe005400e805501aa3dc41c8839314a1015617f8015001e01ec17185f4809b442c13c400f823a070c02683cd001e01ec171841500ea0a8c03e8055222901d617183cb006e10542f8809100e900de01b975b0282317414c808480eb00cc1e582e31c464f5406e82d900ea632406f4091879a0f2c171830b24ee46e42db864512f20c8c19281d3006e0724c3e408d8da200543694069ae2e0064138404d83861054026806901c236a4228827880d30bfc0268415001e01ec171801903ce1f0c22c93f31bde01a4a4a87db32720a0ca0d960332c901a60f3807b05c601a4a0197ef250e029c1aa9969018a4cba026c415001e01ec171910b24060d7c026989527e6038462983d2809b003c03d82e3009a0d7c00e8415236e19141b48337011a038462981a313c614244a68d43019102360f387c308b2065c565810e81130b8c6a840859b5216ba007c0db0796003c03d82e30121012605a839f03d5003e06d8049013a003a027d8d30065003e20a80db079a012406c807b05c60d6c0429115112a09a4007804f30c20452027c59b142e013c046408580f6036402480db00660b8c1e683cb01ba0224042826901c6035cb0f88b506e236a414440d7ae5a035a072cb59073e292a06bc2e301ae116414440e380660364c69408980f60b8c06d83cb06b6105406c829903fe07f40448573001e141418c40dd85da037437c907105ee3f741128f4a81bb3dc41128fdf2049012603d82e301b60f2c0248091aeb60a640484049882a01ec17180db079a036401980e306a2005406e829904d2634c1b18895002643f4024914905ca01f2024d1cd0091038e03d80d901b60f34171835b28fe00cc8e680e3053209a4c6980d72b925f42071c2e301bb4df41b140db833e007406c807b05c60cdc019835f002a009420a83dd31a60e4c1c88257096233cc5fc40d980f60b8c09f803b00f60b8c2df84152216480c06c8351053200cc9be831705da171454640d9882a46e42df807b05c60bfc16f870f00f90276025809c81af2ecc0658bb68093012409d403fa4ee00fa06ac05b0065034e198867d02cd0346a0e8f7081130a3404440c184a2001c10240a995e64c645884063866e18740548299004e018c5ab829f072901ae3d9935080930cdc01380610c6e1ecc2af8555010200cc01080c126564a44035891d1226200c8d494cd01ce24dc11280030a120124a06406b80c20084013803301021ecc9959291281201ac42b8803299a10f4001406b80c2008401980270f665024060918f0196029c06880610042009c01980810f664cac94885090abe15540358adb01a608a4ba6406b8102157c00a835100d62b72069c0810abe01ac5af40d186a60d3456d406180c2157c11c40618abe03441ae806101c1034605383bb31f1018606581f1004e00ccbda83eb2e1e051c0de81b9014e008406080810f8a04248cd833700c24e72065c0c30dee157c12440c38066009c31b80812b6a66c2058c2c9285a07141b94087810e05b405381f70652027a03cc299004d013600a81d9033d00ce02680b1053200ca026c079009a046a03cc0cb0186007400a8357272e0134535832d14e24c1c5189401070a294c0b4938b2f86020400182bd0316600c03c8337014e1a8cc0596ae81970134bfa40c3809a030c0268a6b003a4c64cd48a70809b00cc0268299016101360198019003a032c9cb835714e20cb40108003262e0132065c02103ba29c419682bd0006062c0e0404d9462013405340c7873e01745eb88bb071102fe00a883d1e0a0a6413487c5233606ec105802701be02fc0db8a4b14a24ca401040bf81be009c08e80bf02762d6417e852f0a9a41f205fc021277e04bc0ca821b030618ea058c0b1017e030e00a97f4817f0cb40588a6b0102009c31b82d714e102e61fa80208163000c010804b0032009c19682bd14e229bc31b986b26b21e9c48a8a3112225b04534946f01bd009e0138a5481570e0494c4027804e00545558003014e009c02580ab00420854552860b01020a3ca0f97bd0a4a1dfc473807910d61a8c9638a93016228d4a3093bb036609ea058c0ab014e009c10a860b00962a94040852500f21a8c963941f0efa06ac0429761003e02c41c38a94816309d4134869d1c45009e0138aa88157009c0158aa8812b5d8400f402780061bdc01397f71549009e04a805b1532009c22c8a9c804f085401080a7004e53a451a96c11545025604a8aa50dee5fda031c063068603c204ac2150162007c04a86ab00321bdc2e280b925564eac05540b98162007c04a86ab0692006437b80b902c21b3c001860b21ad02c60018095153e1aa4053883d069a0cdc10a8a930c16305204ac0191555024604a8da91865020e7ad8227044240ca040c1df0041014e26880388093024428482c7087a0012020c6372352244c350892516ad005e00b82692fb5005e9448139000e094408e8595053a0e948c082410b5216ac049883d03ca3134008d7173266490c76484eb1f19001e00685d30bae0f6c08480a7081a005c07e987b009240ec00387c30ab62b3c008800f0995))) (q (q (ReplayFast.packedGroup 6 0x4f4071800901b2009c66c400980660004008836d023a016c0048f708023001408480b2800f0474019805b1ee2000400a8269000a000c00e836d067e001c04380531aca2d62007c1e727f65064943400d88fe59aa004c01d077a00cc19f801501f6015405480b115aa449c93680bb31e9001e00a80fb015e01540584005800605840188105275600341b6898d00da09d403d814b0d6209a40138015290216ac04c81cd28060194c64808900dd000e004800d001e000c2ac8008800700440018005107a003c00480070b76095403c8033007e0a74048948b0042018c1108637008224da008c005001e01e41348003000a0024003829d0122522c41e803f0c6e0ec41d28241010a023c13a86d7018216ec13b80170022004c1e787bf0ee207540de82eb17461424a97872116ae364c05b40118b5616a400380112105004e019845d16b2020406198d700d5003e007800300120304002800700ae16546c583a504d2004c04f963f056e07140de8034801f003c13480050012000c003829d0dae20f400c80f9037a073415797d080330a7402b8d8d0d69003e001805d000b0024209800500121564004800d000a000c00380570b2a0a740608d8b0482004c13c963f039a0ada002c0090006001c0068005001e023c042826901221b5c12083a506da036c073809304f209ac2d5892b039a045c88e9717003203ec44084ae801f0024001800705390016004800d0006001c2dd805704d2023c042829d0dae0db401280db01ba24aca268e4503a1000e00780090212002403d8d8b00260a74002859500da094436b83130aa620dcc9383310006182c034400f801201b40048313066e01ec17f8609000a00ac00785bf01ae00948b680d2801f0c4c16f4009803e008c0048037005e003c41e8eed1e0a45a43c38043008e0b4201bc01f001207940118037003e002404a800f107a1054b8b83eb01c10026011812300464e340118009003e003c41e8277007a09d41cd854d008900f60078023007a0214bcc912d2b3203ac03a40238016003c00f804d1e0a527401197af0046007c03c804900c10136005804c80bb3e5406f404d80ba003c00f827700f200cc026827504d203bc030859b011a15f42c091f505f201cc3e2801500fa33942268615175a0322039c0c71fde03d4065966080c300cc00784b502b60bf202ec11d0047003c00f883d04ee00cc0268275016601740198097291612d401980e10046028202ec01f006601340078269018a363475780de809b007c03c804988fe1052022c033078e01fc0398a4105fa061468e403f80c207a201ec079003d003e13b800e803f007c13b8031007a475c38d403d803e09dc13a803d2fde500c08e801500621c6c64b84150b460b04026403d807a09a400f8277002a00c438d8c97015a01f434991f50f86033c06680a72bba02f201ec36d010a023c13b801f04d209d401e80d9023a00c438d8c97012e00fc13c403d86da00740198085011e09a413a811d003e09dc00a803101fa1c6c04b809d007e034407d8044803f007c13b803104ea002c07080330006008e6298614803f09dc13a801f004611649c08031001600cc07b86150005008e13b801f009209dc00f801d006209d408e9075072200cc0118025078e4e3402e4023823a105401980312372442c52084150c2a01fc9c38c5301c21bcc01e401f8046007a01bc2e3006d0236171808c80c309f40304087810e007a059c0bf003d027e17180b2804f027c01340b18162007a04dc2e30135032e13e80ca818709f4061407d85c601f2015c27d005503e617a801e81e70b8c07940cd85c6033207bc2e303c503d6171817081e30b5401340ef84fa0b9a076c439004d03ae2da801e81d30b8c13f40e78b7a007a071d00d004d037600f93c7004d036e01383f3003d036601391c5003d035e01382e32e61033e17188f0818f0b8c19e40c58622007a05ac2e3332d02b61719774815355cc01340a785c650da052d3e3003d02764988026813347940134097860a007a048c303003d023e0fc801e8117033c013408583ee007a03ac27d042d015611d802680470474018803304d209d40fc81f700aa008c03a8303007e12d203ac023006612d413a81f724ee4a346cc808e80ab00cc134801d00ea1674495834b00aa0bf203ac1f703f209d4018803304d23db403a8303007e4234112901a807f105493b928d014a00fa03ac03103ee07e413a80a7006609a400e907500ea141402e83c680eb105401880a704d20a4c1489277251a16dc21980fb0032025c0f780ef18a6046401f405d9fde05fc0108a4f036e5cdc521405586fe612cb7c8aee809f00741a28032809302b400e4031801e083402a80310002012c04c403b80920c5c14c80608063003c045807b001e015401881c3079a00ec025804f23ae3a02027c04b05c61c5446281808077015403d82e3001e00c41e683cb06b65b1417993ea806300c400a8019001e5b12018c0550062012c007803b079a013c54284ba809f015414c802700f60b8c01883510616012c0078b1706ba017428480c7009d017602a8299004e01ec171803106a20c2c019804b001e2c5c01d835d31a62f741cf93f712f625f41c48bd70a1e11ea018c00f162e0d7403d803104d200cc02e99b321490176019835d05c62f74143805d0d561714b2c8f8a8063) (ReplayFast.packedGroup 4 0x6a009c0090aaa0424018800b001200642aa810900623c1400e839f00264aac7b8401980f600aa005c00b003100ae08e80188007000c0514027800601c2012c0031501008e00184708043000c18b401f800603a200ec00314650066001805e802f000c14a4013800604b2008c0032bf1003e00195aa801b000cacb40098006067a003c00319c500165478003823a00140038f6d00060354006801500122c5c0078f0501e5003e00e839320e9003608e8f6d01aa0d7401993ab2dba2c52004c11d000a001c7b680d5006609a413a8003002a004458b801d001241d406a8399070228fc0078ae08013000c08e8005000e3db406a8033002200745888015162e0d743d3830d111e23ac13493b5147e021ca319074800f047400280030066001c0049817016a026c00a8105147e016458b40098006001c0028009162e0054094990680130214003803304d204740028003001220f4077801d320e487437480b115c203c41c080a505fa022c0134009800e00cc1348277000a000c0048079020a0044033800d023a0bf403b948b0e92025c0414009803a641c152921d162202c457080ab0a4200e2003c033023a001412a800100b600547b88007009e3c1402580790076008407280b90f665832003c11d006600041348275000a000c008836d000e)) (q (ReplayFast.packedGroup 2 0x600c800102c2000e00680308003002441e8023002200240008555021200c400540018002155400c800500064eac00f4005804e00c2001c0150009000600485550032004c000800b006216ec1e583cd000600842a9800f01da4ea41ee80510049000600985550042006400080292756001c0188349002e) (ReplayFast.packedGroup 0 0x32000401680030055)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40488 : (runProg 6 (evenMask 217) (s40488,get4 s40488 0) p40488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h34 h44 h76 h82 h84 h88 h94 h98 h102 h104 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s40488 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,(R (R Z7133 u34 34) u98 98),(R u1 Z3 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),Z4851,(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨Z1817,(R Z5175 u106 106),Z1817,Z1817⟩,⟨Z2750,(R Z5760 u102 102),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3603,(R Z7641 u94 94),(R u65 Z226 65)⟩,⟨Z1142,(R (R Z4944 u12 12) u76 76),Z1142,Z1142⟩,⟨Z2104,(R (R Z5285 u84 84) u106 106),Z2104,Z2104⟩,⟨(R u104 (R u88 Z2905 88) 104),Z5869,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z406,Z3794,Z406,Z406⟩,⟨Z1318,(R (R Z5009 u12 12) u76 76),Z1318,Z1318⟩,⟨Z2343,(R Z5402 u106 106),Z2343,Z2343⟩,⟨(R u44 Z3087 44),(R (R Z6535 u34 34) u98 98),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z689,Z4311,Z689,Z689⟩,⟨Z1504,Z5078,Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z5589 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3244 63),(R (R Z6845 u34 34) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,(R Z7349 u94 94),(R u65 Z32 65)⟩,⟨Z978,Z4879,Z978,Z978⟩,⟨Z1896,(R (R Z5199 u84 84) u102 102),Z1896,Z1896⟩,⟨Z2797,Z5785,Z2797,Z2797⟩⟩,⟨⟨Z268,Z3661,(R (R (R Z7691 u34 34) u94 94) u98 98),Z268⟩,⟨(R u88 Z1217 88),(R (R Z4960 u12 12) u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2146,Z5317,Z2146,Z2146⟩,⟨Z2961,(R (R Z6064 u34 34) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),Z3842,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R (R (R Z5025 u12 12) u76 76) u102 102),Z1371,Z1371⟩,⟨Z2360,Z5454,Z2360,Z2360⟩,⟨Z3124,(R (R Z6566 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R Z721 u94 94),(R Z4668 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1520,Z5111,Z1520,Z1520⟩,⟨(R u49 Z2598 49),Z5660,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3263 127),(R (R Z6936 u34 34) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R Z7436 u94 94),(R u65 Z115 65)⟩,⟨Z1057,(R (R (R Z4912 u12 12) u76 76) u102 102),Z1057,Z1057⟩,⟨(R Z1948 u40 40),(R (R Z5226 u84 84) u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2837 127),(R Z5812 u102 102),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3701,(R (R Z7746 u34 34) u98 98),(R u15 Z308 15)⟩,⟨Z1256,(R (R Z4976 u12 12) u76 76),Z1256,Z1256⟩,⟨(R Z2240 u108 108),Z5361,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2998,(R (R Z6254 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3877,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1401,(R (R (R Z5041 u12 12) u76 76) u106 106),Z1401,Z1401⟩,⟨Z2390,Z5526,Z2390,Z2390⟩,⟨Z3182,(R (R Z6721 u34 34) u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4743 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1627 u24 24),(R Z5141 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2660,Z5714,Z2660,Z2660⟩,⟨(R u127 Z3295 127),(R (R Z6993 u34 34) u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3560,(R Z7586 u94 94),(R Z165 u12 12)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R (R (R Z4928 u12 12) u76 76) u84 84) u102 102),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u104 Z2065 104),(R Z5258 u84 84),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z5839 u106 106),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z3756,Z7849,(R Z375 u40 40)⟩,⟨(R Z1287 u81 81),(R (R Z4992 u12 12) u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2295,Z5379,Z2295,Z2295⟩,⟨(R u63 Z3037 63),(R (R Z6454 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4087 u12 12) u76 76) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1447,(R Z5058 u84 84),Z1447,Z1447⟩,⟨(R Z2478 u40 40),(R (R Z5552 u102 102) u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3214,(R (R Z6783 u34 34) u98 98),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z768 15),Z4767,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1786,(R (R Z5158 u102 102) u106 106),Z1786,Z1786⟩,⟨(R Z2697 u84 84),(R Z5737 u106 106),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3335,(R (R Z7058 u34 34) u98 98),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,Z7168,(R u1 Z12 1)⟩,⟨Z922,Z4856,Z922,Z922⟩,⟨Z1828,Z5183,Z1828,Z1828⟩,⟨Z2757,Z5764,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z237 65),Z3615,(R (R Z7646 u34 34) u98 98),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R (R Z4948 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2109,(R (R Z5293 u84 84) u106 106),Z2109,Z2109⟩,⟨(R u49 Z2927 49),(R (R Z5915 u34 34) u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3813,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u82 Z1328 82),(R (R Z5013 u12 12) u76 76),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2348,Z5412,Z2348,Z2348⟩,⟨Z3101,(R (R Z6540 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z694,(R Z4525 u106 106),Z694,Z694⟩,⟨Z1508,Z5085,Z1508,Z1508⟩,⟨Z2541,(R Z5608 u102 102),Z2541,Z2541⟩,⟨(R u127 Z3250 127),Z6881,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R (R Z7358 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4888 u106 106),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1913,(R Z5209 u84 84),Z1913,Z1913⟩,⟨(R Z2803 u102 102),(R Z5790 u102 102),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z281,Z3668,(R (R (R Z7696 u34 34) u94 94) u98 98),Z281⟩,⟨(R u88 Z1224 88),(R (R Z4964 u12 12) u76 76),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2155,(R Z5333 u106 106),Z2155,Z2155⟩,⟨Z2977,Z6096,Z2977,Z2977⟩⟩,⟨⟨Z478,Z3849,Z478,Z478⟩,⟨Z1382,(R (R (R Z5029 u12 12) u76 76) u106 106),Z1382,Z1382⟩,⟨Z2364,Z5463,Z2364,Z2364⟩,⟨(R u63 Z3140 63),Z6622,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4700,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1553,Z5127,Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z5671,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3267 63),Z6968,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,(R (R Z7447 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1064,(R (R Z4916 u12 12) u76 76),Z1064,Z1064⟩,⟨(R Z2002 u40 40),(R Z5234 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2847 127),(R Z5816 u102 102),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3710,(R (R Z7757 u34 34) u98 98),(R u79 Z331 79)⟩,⟨Z1262,(R (R Z4980 u12 12) u76 76),Z1262,Z1262⟩,⟨(R u44 Z2245 44),(R Z5366 u106 106),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3009,(R (R Z6310 u34 34) u98 98),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z524 15),Z3881,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1409,(R (R Z5045 u12 12) u76 76),Z1409,Z1409⟩,⟨(R Z2398 u102 102),(R Z5533 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3195,Z6733,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4747 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),Z5146,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2667,(R Z5720 u102 102),Z2667,Z2667⟩,⟨(R u127 Z3299 127),(R (R Z6999 u34 34) u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3572,(R (R Z7591 u34 34) u98 98),(R Z189 u76 76)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R (R Z4932 u12 12) u76 76) u84 84),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u104 Z2075 104),(R Z5266 u84 84),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u88 Z2889 88),(R Z5846 u106 106),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3761,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1292,(R (R Z4997 u12 12) u76 76),Z1292,Z1292⟩,⟨Z2319,(R (R Z5383 u102 102) u106 106),Z2319,Z2319⟩,⟨(R u127 Z3051 127),Z6464,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4100 u12 12) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1470,(R Z5063 u84 84),Z1470,Z1470⟩,⟨(R u49 Z2511 49),(R Z5558 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3224,Z6816,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z792 79),Z4785,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1791,(R Z5163 u102 102),Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z5747,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3353,(R (R Z7097 u34 34) u98 98),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,Z7305,(R u65 Z20 65)⟩,⟨Z960,(R Z4861 u106 106),Z960,Z960⟩,⟨Z1854,Z5190,Z1854,Z1854⟩,⟨Z2773,(R Z5771 u106 106),Z2773,Z2773⟩⟩,⟨⟨Z247,Z3619,(R (R Z7651 u34 34) u98 98),Z247⟩,⟨(R u88 Z1161 88),(R (R Z4952 u12 12) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),(R (R Z5297 u84 84) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),Z6032,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1337 u94 94),(R (R Z5017 u12 12) u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2352,Z5416,Z2352,Z2352⟩,⟨Z3112,(R (R Z6555 u34 34) u98 98),Z3112,Z3112⟩⟩,⟨⟨Z706,Z4572,Z706,Z706⟩,⟨Z1512,Z5090,Z1512,Z1512⟩,⟨(R u113 Z2568 113),(R Z5636 u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),Z6917,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3505,Z7395,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1025,(R (R (R Z4904 u12 12) u76 76) u84 84),Z1025,Z1025⟩,⟨(R Z1920 u102 102),(R (R Z5213 u84 84) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2808 63),(R (R Z5797 u102 102) u106 106),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z290,Z3680,(R Z7732 u94 94),Z290⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z4968 u12 12) u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u44 Z2198 44),Z5341,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2986,Z6124,Z2986,Z2986⟩⟩,⟨⟨(R Z483 u12 12),Z3861,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1390,(R (R Z5033 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2368,Z5471,Z2368,Z2368⟩,⟨(R u127 Z3154 127),Z6700,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4735 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5131 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R Z5692 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3271 63),Z6979,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3538,Z7486,(R u65 Z130 65)⟩,⟨(R Z1074 u81 81),(R (R Z4920 u12 12) u76 76),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 Z2009 104),(R (R Z5238 u84 84) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2855,(R Z5822 u106 106),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3732,(R (R Z7765 u34 34) u98 98),(R u79 Z341 79)⟩,⟨Z1268,(R (R (R Z4984 u12 12) u76 76) u106 106),Z1268,Z1268⟩,⟨(R u44 Z2253 44),Z5370,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3015 u106 106),Z6404,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),Z3886,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1427,(R (R Z5049 u12 12) u76 76),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5537,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3199,Z6744,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z753 79),(R Z4751 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5150 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,(R Z5724 u102 102),Z2678,Z2678⟩,⟨Z3318,Z7026,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3579,(R (R Z7596 u34 34) u98 98),(R (R Z193 u76 76) u84 84)⟩,⟨(R u82 Z1109 82),(R (R (R Z4936 u12 12) u76 76) u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5270 u84 84) u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u104 Z2897 104),(R Z5850 u106 106),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3765,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1300,(R (R Z5001 u12 12) u76 76),Z1300,Z1300⟩,⟨Z2329,(R Z5389 u102 102),Z2329,Z2329⟩,⟨(R u127 Z3062 127),(R (R (R Z6494 u34 34) u94 94) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4111 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1492,(R Z5068 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z5565,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3228 u94 94),(R (R (R Z6829 u34 34) u94 94) u98 98),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4792 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1800,Z5167,Z1800,Z1800⟩,⟨(R u113 Z2731 113),Z5752,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3372,Z7114,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R Z7332 u94 94),(R u65 Z25 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4872 u102 102),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1873,(R Z5194 u84 84),Z1873,Z1873⟩,⟨Z2781,Z5775,Z2781,Z2781⟩⟩,⟨⟨Z261,Z3645,Z7686,Z261⟩,⟨(R u88 Z1210 88),(R (R Z4956 u12 12) u76 76),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u44 Z2137 44),(R Z5309 u84 84),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2953 113),Z6056,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3829,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R (R (R Z5021 u12 12) u76 76) u102 102),Z1364,Z1364⟩,⟨Z2356,Z5430,Z2356,Z2356⟩,⟨(R Z3120 u108 108),(R (R Z6560 u34 34) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z715,Z4640,Z715,Z715⟩,⟨Z1516,(R Z5106 u102 102),Z1516,Z1516⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z5654 u102 102),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3258 127),(R (R Z6922 u34 34) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R (R Z7424 u34 34) u98 98),Z88⟩,⟨Z1048,(R (R Z4908 u12 12) u76 76),Z1048,Z1048⟩,⟨Z1933,(R Z5220 u84 84),Z1933,Z1933⟩,⟨(R u63 Z2823 63),(R (R Z5801 u102 102) u106 106),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z297 u102 102),Z3686,(R (R Z7740 u34 34) u98 98),(R Z297 u102 102)⟩,⟨Z1235,(R (R (R Z4972 u12 12) u76 76) u106 106),Z1235,Z1235⟩,⟨Z2235,Z5355,Z2235,Z2235⟩,⟨Z2990,(R (R Z6132 u34 34) u98 98),Z2990,Z2990⟩⟩,⟨⟨Z502,Z3868,Z502,Z502⟩,⟨Z1395,(R (R (R Z5037 u12 12) u76 76) u106 106),Z1395,Z1395⟩,⟨Z2372,Z5521,Z2372,Z2372⟩,⟨(R u127 Z3165 127),Z6716,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4739 u12 12) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5137,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,Z5704,Z2645,Z2645⟩,⟨(R u127 Z3291 127),(R Z6989 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z153,Z3543,(R (R Z7568 u34 34) u98 98),Z153⟩,⟨Z1085,(R (R (R Z4924 u12 12) u76 76) u84 84),Z1085,Z1085⟩,⟨(R u104 Z2061 104),(R Z5250 u84 84),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2880 u40 40),Z5829,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z349,Z3742,Z7774,Z349⟩,⟨(R Z1282 u81 81),(R (R Z4988 u12 12) u76 76),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u44 Z2263 44),Z5374,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u63 Z3024 63),(R (R Z6411 u34 34) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,(R (R Z4059 u12 12) u76 76),Z618,Z618⟩,⟨(R Z1443 u76 76),(R (R Z5053 u12 12) u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5544 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3203,Z6777,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z761 15),Z4760,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5154,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2690,(R Z5733 u106 106),Z2690,Z2690⟩,⟨Z3324,Z7035,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3595,(R Z7635 u94 94),(R u1 Z211 1)⟩,⟨(R u88 Z1118 88),(R (R Z4940 u12 12) u76 76),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2083,(R (R Z5281 u84 84) u102 102),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2901 88) 104),Z5857,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3773,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1310 u18 18),(R (R (R Z5005 u12 12) u76 76) u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2339,Z5395,Z2339,Z2339⟩,⟨(R u44 Z3074 44),(R Z6520 u94 94),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z671,Z4135,Z671,Z671⟩,⟨(R Z1497 u94 94),(R Z5072 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2528 113),Z5581,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3235 63),(R (R Z6839 u34 34) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u82 Z908 82),Z4815,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1812,Z5171,Z1812,Z1812⟩,⟨(R u113 Z2739 113),(R Z5756 u102 102),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3380,(R Z7127 u94 94),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3397,(R (R Z7134 u34 34) u98 98),(R u1 Z5 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4852 u106 106),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1818,(R Z5176 u106 106),Z1818,Z1818⟩,⟨Z2753,(R Z5761 u106 106),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3604,(R Z7642 u94 94),(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),(R (R (R Z4945 u12 12) u76 76) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2105,(R Z5288 u84 84),Z2105,Z2105⟩,⟨Z2912,Z5870,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z408 1),Z3799,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u82 Z1322 82),(R (R Z5010 u12 12) u76 76),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2344,Z5404,Z2344,Z2344⟩,⟨(R u44 Z3091 44),(R (R Z6536 u34 34) u98 98),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z690,Z4323,Z690,Z690⟩,⟨Z1505,(R Z5079 u102 102),Z1505,Z1505⟩,⟨(R u113 Z2535 113),Z5598,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3247 63),(R (R Z6846 u34 34) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3464,(R Z7351 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨Z979,(R Z4885 u106 106),Z979,Z979⟩,⟨Z1897,(R Z5205 u84 84),Z1897,Z1897⟩,⟨(R Z2800 u102 102),Z5787,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z272,Z3663,(R (R (R Z7693 u34 34) u94 94) u98 98),Z272⟩,⟨(R u88 Z1218 88),(R (R Z4961 u12 12) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u44 Z2148 44),Z5328,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2965,Z6071,Z2965,Z2965⟩⟩,⟨⟨Z455,Z3843,Z455,Z455⟩,⟨Z1375,(R (R (R Z5026 u12 12) u76 76) u102 102),Z1375,Z1375⟩,⟨Z2361,(R Z5455 u102 102),Z2361,Z2361⟩,⟨(R u63 Z3127 63),(R (R Z6567 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4672 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1522,Z5112,Z1522,Z1522⟩,⟨(R u49 Z2610 49),Z5661,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3264,Z6943,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R Z7443 u94 94),(R u65 Z116 65)⟩,⟨Z1058,(R (R Z4913 u12 12) u76 76),Z1058,Z1058⟩,⟨(R (R Z1950 u34 34) u40 40),(R (R Z5228 u84 84) u106 106),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u127 Z2840 127),(R Z5813 u102 102),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3703,(R (R Z7747 u34 34) u98 98),(R u15 Z309 15)⟩,⟨Z1257,(R (R Z4977 u12 12) u76 76),Z1257,Z1257⟩,⟨Z2241,Z5363,Z2241,Z2241⟩,⟨Z3002,(R (R Z6255 u34 34) u98 98),Z3002,Z3002⟩⟩,⟨⟨(R Z510 u106 106),Z3878,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1403,(R (R Z5042 u12 12) u76 76),Z1403,Z1403⟩,⟨(R (R Z2395 u102 102) u106 106),Z5528,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3184,Z6727,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4744 u12 12) u76 76) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1628 u24 24),Z5143,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2664,Z5715,Z2664,Z2664⟩,⟨(R u127 Z3296 127),(R (R Z6995 u34 34) u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3561,(R Z7587 u94 94),(R Z166 u12 12)⟩,⟨(R (R Z1099 u18 18) u24 24),(R (R (R Z4929 u12 12) u76 76) u84 84),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R u104 Z2066 104),(R (R Z5259 u84 84) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z5842 u106 106),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3758,Z7851,(R (R Z376 u24 24) u40 40)⟩,⟨Z1288,(R (R (R Z4993 u12 12) u76 76) u102 102),Z1288,Z1288⟩,⟨Z2300,Z5380,Z2300,Z2300⟩,⟨(R u127 Z3045 127),(R (R Z6455 u34 34) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4088 u12 12) u76 76) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,(R Z5059 u84 84),Z1452,Z1452⟩,⟨(R u104 Z2494 104),(R Z5554 u102 102),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3215,Z6790,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4775 u84 84) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1787,(R Z5160 u102 102),Z1787,Z1787⟩,⟨(R Z2698 u84 84),Z5744,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3341,(R (R Z7072 u34 34) u98 98),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,Z7295,(R u1 Z15 1)⟩,⟨Z925,Z4858,Z925,Z925⟩,⟨(R u44 Z1838 44),Z5187,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2767,Z5766,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z238 65),Z3616,(R (R Z7648 u34 34) u98 98),(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),(R (R Z4949 u12 12) u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2122,(R (R Z5294 u84 84) u106 106),Z2122,Z2122⟩,⟨(R u49 Z2930 49),(R (R Z5990 u34 34) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3814,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u82 Z1329 82),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2349,Z5413,Z2349,Z2349⟩,⟨Z3106,(R (R Z6546 u34 34) u98 98),Z3106,Z3106⟩⟩,⟨⟨Z695,(R Z4527 u106 106),Z695,Z695⟩,⟨Z1509,Z5086,Z1509,Z1509⟩,⟨(R u49 Z2542 49),Z5615,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),Z6882,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R (R Z7360 u34 34) u98 98),(R u1 Z40 1)⟩,⟨(R Z995 u24 24),Z4890,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1917,(R Z5210 u84 84),Z1917,Z1917⟩,⟨(R Z2804 u102 102),(R Z5791 u102 102),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z284,Z3670,(R Z7727 u94 94),Z284⟩,⟨(R u88 Z1228 88),(R (R Z4965 u12 12) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2161 u34 34),Z5336,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2978,Z6100,Z2978,Z2978⟩⟩,⟨⟨(R Z480 u12 12),Z3854,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1387,(R (R Z5030 u12 12) u76 76),Z1387,Z1387⟩,⟨Z2365,(R Z5464 u102 102),Z2365,Z2365⟩,⟨(R u127 Z3151 127),Z6628,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4708,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5128,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z5673 u102 102) u106 106),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3268 63),(R Z6971 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3533,(R (R Z7450 u34 34) u98 98),(R u65 Z127 65)⟩,⟨(R Z1070 u81 81),(R (R Z4917 u12 12) u76 76),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u104 Z2004 104),(R Z5235 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2849 127),(R Z5818 u106 106),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3725,(R (R Z7758 u34 34) u98 98),(R u79 Z334 79)⟩,⟨Z1264,(R (R Z4981 u12 12) u76 76),Z1264,Z1264⟩,⟨(R u44 Z2247 44),Z5367,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3012 u106 106),(R (R Z6311 u34 34) u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z3883,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,(R (R Z5046 u12 12) u76 76),Z1412,Z1412⟩,⟨(R (R Z2399 u102 102) u106 106),Z5534,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3196,Z6735,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4748 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u88 Z1649 88),Z5147,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2668,(R Z5721 u102 102),Z2668,Z2668⟩,⟨(R u127 Z3300 127),(R (R Z7000 u34 34) u98 98),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3575,(R (R Z7593 u34 34) u98 98),(R Z190 u84 84)⟩,⟨(R u88 Z1105 88),(R (R (R Z4933 u12 12) u76 76) u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u104 Z2076 104),(R Z5267 u84 84),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2891 104),(R Z5847 u106 106),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3762,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1294,(R (R Z4998 u12 12) u76 76),Z1294,Z1294⟩,⟨Z2326,(R Z5386 u102 102),Z2326,Z2326⟩,⟨(R u127 Z3056 127),Z6472,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4104 u12 12) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1471,(R (R Z5064 u84 84) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2515 49),(R Z5559 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3225 u94 94),(R Z6818 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z793 79),Z4788,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1796,(R Z5164 u102 102),Z1796,Z1796⟩,⟨(R u49 Z2707 49),Z5749,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3355,Z7104,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,(R Z7321 u94 94),(R u65 Z21 65)⟩,⟨Z961,Z4862,Z961,Z961⟩,⟨(R u104 Z1863 104),Z5191,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2775,(R Z5772 u106 106),Z2775,Z2775⟩⟩,⟨⟨Z249,Z3620,Z7683,Z249⟩,⟨(R u88 Z1162 88),(R (R Z4953 u12 12) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),(R Z5303 u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),Z6043,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3826,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,(R (R Z5018 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2353,Z5417,Z2353,Z2353⟩,⟨Z3115,(R (R Z6556 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z708,(R (R Z4596 u102 102) u106 106),Z708,Z708⟩,⟨Z1513,Z5103,Z1513,Z1513⟩,⟨(R u113 Z2569 113),Z5639,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3255 127),Z6919,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3508,Z7396,(R u65 Z66 65)⟩,⟨Z1044,(R (R Z4905 u12 12) u76 76),Z1044,Z1044⟩,⟨(R Z1922 u102 102),(R Z5214 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2811 63),(R (R Z5798 u102 102) u106 106),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z294,Z3682,(R (R Z7733 u34 34) u98 98),Z294⟩,⟨(R u88 Z1232 88),(R (R Z4969 u12 12) u76 76),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2229,Z5352,Z2229,Z2229⟩,⟨Z2987,(R Z6128 u94 94),Z2987,Z2987⟩⟩,⟨⟨Z484,Z3862,Z484,Z484⟩,⟨Z1392,(R (R Z5034 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2369,Z5484,Z2369,Z2369⟩,⟨(R u127 Z3162 127),Z6712,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4736 u12 12) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5134,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z5694,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3272 63),Z6980,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z139,Z3539,Z7487,Z139⟩,⟨(R Z1075 u81 81),(R (R (R Z4921 u12 12) u76 76) u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 Z2010 104),(R (R Z5240 u84 84) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2859,Z5823,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3733,(R (R Z7766 u34 34) u98 98),(R u79 Z343 79)⟩,⟨Z1273,(R (R Z4985 u12 12) u76 76),Z1273,Z1273⟩,⟨(R u44 Z2254 44),Z5371,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3016 u106 106),(R Z6408 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z3976 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1433,(R (R Z5050 u12 12) u76 76),Z1433,Z1433⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5538,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3200,(R Z6768 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z757 79),Z4754,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5151,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2681,(R Z5725 u106 106),Z2681,Z2681⟩,⟨Z3319,Z7031,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z194,Z3589,Z7630,Z194⟩,⟨Z1112,(R (R Z4937 u12 12) u76 76),Z1112,Z1112⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5272 u84 84),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u88 Z2898 88),(R Z5851 u106 106),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 Z392 104),Z3767,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1301,(R (R Z5002 u12 12) u76 76),Z1301,Z1301⟩,⟨Z2330,(R Z5390 u106 106),Z2330,Z2330⟩,⟨(R u127 Z3063 127),(R (R (R Z6495 u34 34) u94 94) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4112 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1494 u94 94),(R Z5069 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2525 113),(R Z5567 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3229 u94 94),(R Z6835 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4797,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,Z5168,Z1808,Z1808⟩,⟨(R u113 Z2732 113),(R Z5753 u102 102),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3373,Z7117,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R (R Z7333 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4874 u102 102),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1892,(R Z5195 u84 84),Z1892,Z1892⟩,⟨Z2788,Z5779,Z2788,Z2788⟩⟩,⟨⟨Z262,Z3647,Z7687,Z262⟩,⟨(R u88 Z1211 88),(R (R (R Z4957 u12 12) u76 76) u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u44 Z2139 44),(R Z5311 u84 84),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2955 113),(R Z6060 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R (R (R (R Z5022 u12 12) u76 76) u102 102) u106 106),Z1366,Z1366⟩,⟨Z2357,Z5431,Z2357,Z2357⟩,⟨(R Z3121 u108 108),(R (R Z6562 u34 34) u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z718 u94 94),Z4648,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1517,(R Z5108 u106 106),Z1517,Z1517⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5655,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3259 127),Z6929,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,Z7431,(R u1 Z91 1)⟩,⟨Z1051,(R (R Z4909 u12 12) u76 76),Z1051,Z1051⟩,⟨Z1934,(R Z5221 u84 84),Z1934,Z1934⟩,⟨(R u63 Z2824 63),(R Z5803 u102 102),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z298 u102 102),Z3688,(R (R Z7742 u34 34) u98 98),(R Z298 u102 102)⟩,⟨Z1236,(R (R Z4973 u12 12) u76 76),Z1236,Z1236⟩,⟨(R Z2236 u108 108),(R Z5356 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2991,Z6156,Z2991,Z2991⟩⟩,⟨⟨(R Z506 u76 76),Z3873,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1396,(R (R (R Z5038 u12 12) u76 76) u106 106),Z1396,Z1396⟩,⟨Z2377,Z5522,Z2377,Z2377⟩,⟨(R u127 Z3166 127),Z6718,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4740 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1606,Z5138,Z1606,Z1606⟩,⟨Z2647,Z5707,Z2647,Z2647⟩,⟨(R u127 Z3292 127),(R Z6990 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z160,Z3553,Z7577,Z160⟩,⟨Z1086,(R (R (R Z4925 u12 12) u76 76) u84 84),Z1086,Z1086⟩,⟨(R u104 Z2062 104),(R Z5253 u84 84),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2881 u24 24),Z5831,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z353,Z3745,Z7806,Z353⟩,⟨(R Z1283 u81 81),(R (R Z4989 u12 12) u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5375 u106 106),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u63 Z3025 63),(R (R Z6412 u34 34) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4072 u12 12) u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5054 u12 12) u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5548,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,Z6778,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z762 15),(R Z4761 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5155,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2694,(R Z5734 u106 106),Z2694,Z2694⟩,⟨Z3325,Z7036,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3596,(R Z7637 u94 94),(R u1 Z213 1)⟩,⟨(R u82 Z1121 82),(R (R Z4941 u12 12) u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2084,(R (R Z5282 u84 84) u102 102),Z2084,Z2084⟩,⟨(R u104 Z2902 104),Z5859,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 Z397 104),Z3774,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1314 u18 18),(R (R Z5006 u12 12) u76 76),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2340,(R Z5399 u106 106),Z2340,Z2340⟩,⟨(R u44 Z3079 44),(R Z6528 u94 94),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z682,Z4149,Z682,Z682⟩,⟨Z1501,Z5074,Z1501,Z1501⟩,⟨(R u113 Z2530 113),Z5583,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3237 63),(R (R Z6840 u34 34) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u82 Z909 82),(R Z4817 u102 102),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1813,(R Z5172 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2743 113),(R Z5757 u102 102),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3392,(R (R Z7128 u34 34) u98 98),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3399,(R (R Z7135 u34 34) u98 98),(R u1 Z7 1)⟩,⟨(R u82 (R Z915 u81 81) 82),Z4853,(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨(R u44 Z1826 44),(R Z5177 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2755,Z5762,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R (R Z7643 u34 34) u98 98),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),(R (R Z4946 u12 12) u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2107,(R Z5290 u84 84),Z2107,Z2107⟩,⟨(R u49 Z2920 49),Z5871,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u82 Z1323 82),(R (R Z5011 u12 12) u76 76),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2345,Z5408,Z2345,Z2345⟩,⟨Z3093,(R (R Z6538 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨Z691,Z4417,Z691,Z691⟩,⟨Z1506,Z5080,Z1506,Z1506⟩,⟨(R u113 Z2537 113),(R Z5599 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3248 127),(R (R Z6847 u34 34) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3465,(R Z7352 u94 94),Z35⟩,⟨Z980,(R Z4886 u106 106),Z980,Z980⟩,⟨Z1911,(R Z5206 u84 84),Z1911,Z1911⟩,⟨Z2801,Z5788,Z2801,Z2801⟩⟩,⟨⟨Z275,Z3665,(R (R (R Z7694 u34 34) u94 94) u98 98),Z275⟩,⟨(R u88 Z1222 88),(R (R Z4962 u12 12) u76 76),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u44 Z2149 44),Z5329,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2966,Z6088,Z2966,Z2966⟩⟩,⟨⟨Z459,Z3847,Z459,Z459⟩,⟨Z1376,(R (R (R Z5027 u12 12) u76 76) u102 102),Z1376,Z1376⟩,⟨Z2362,Z5456,Z2362,Z2362⟩,⟨(R u63 Z3128 63),(R (R Z6568 u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4684,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1525,Z5114,Z1525,Z1525⟩,⟨Z2619,Z5662,Z2619,Z2619⟩,⟨(R u63 Z3265 63),Z6945,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,(R (R Z7444 u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z1059,(R (R (R Z4914 u12 12) u76 76) u106 106),Z1059,Z1059⟩,⟨Z1977,(R Z5231 u84 84),Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z5814 u102 102),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3704,(R (R Z7755 u34 34) u98 98),(R u15 Z320 15)⟩,⟨Z1259,(R (R Z4978 u12 12) u76 76),Z1259,Z1259⟩,⟨(R u44 Z2243 44),(R Z5364 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3004,(R (R Z6256 u34 34) u98 98),Z3004,Z3004⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3879,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1405,(R (R Z5043 u12 12) u76 76),Z1405,Z1405⟩,⟨(R (R Z2396 u102 102) u106 106),Z5531,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3190,Z6728,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4745 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,Z5144,Z1629,Z1629⟩,⟨Z2665,Z5716,Z2665,Z2665⟩,⟨(R u127 Z3297 127),(R (R Z6997 u34 34) u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3563,(R (R Z7588 u34 34) u98 98),(R Z167 u12 12)⟩,⟨(R Z1100 u24 24),(R (R (R (R Z4930 u12 12) u76 76) u84 84) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 Z2073 104),(R (R Z5261 u84 84) u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2886,(R Z5843 u106 106),Z2886,Z2886⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3759,Z7852,(R (R Z377 u24 24) u40 40)⟩,⟨Z1289,(R (R (R Z4995 u12 12) u76 76) u106 106),Z1289,Z1289⟩,⟨Z2316,Z5381,Z2316,Z2316⟩,⟨(R u127 Z3049 127),(R (R Z6456 u34 34) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4092 u12 12) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1454,(R Z5061 u84 84),Z1454,Z1454⟩,⟨(R u104 Z2495 104),(R Z5555 u102 102),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3217,Z6791,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z787 79),(R Z4780 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1788,(R Z5161 u102 102),Z1788,Z1788⟩,⟨(R Z2699 u84 84),Z5745,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3351,Z7095,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R Z7296 u94 94),(R u1 Z18 1)⟩,⟨Z940,(R Z4859 u102 102),Z940,Z940⟩,⟨(R u104 Z1850 104),Z5188,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2768,(R Z5769 u106 106),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3617,(R (R Z7649 u34 34) u98 98),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),(R (R Z4950 u12 12) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2125,(R (R Z5295 u84 84) u106 106),Z2125,Z2125⟩,⟨(R u49 Z2932 49),(R (R Z5991 u34 34) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3816,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1330,(R (R Z5015 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2350,Z5414,Z2350,Z2350⟩,⟨Z3108,(R (R Z6547 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z702,(R Z4556 u102 102),Z702,Z702⟩,⟨Z1510,Z5087,Z1510,Z1510⟩,⟨(R u49 Z2543 49),(R Z5623 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),Z6889,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R (R Z7361 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z4894,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z1918 u102 102),(R Z5211 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2805 u102 102),(R Z5792 u102 102),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z285,Z3672,(R Z7730 u94 94),Z285⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z4966 u12 12) u76 76),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2189,Z5337,Z2189,Z2189⟩,⟨Z2981,Z6112,Z2981,Z2981⟩⟩,⟨⟨(R Z481 u12 12),Z3859,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1388,(R (R Z5031 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2366,Z5465,Z2366,Z2366⟩,⟨(R u127 Z3152 127),Z6672,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4733 u12 12) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5129 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),(R Z5679 u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3269 63),(R (R Z6972 u34 34) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3534,(R (R Z7451 u34 34) u98 98),(R u65 Z128 65)⟩,⟨(R Z1071 u81 81),(R (R Z4918 u12 12) u76 76),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u104 Z2006 104),(R Z5236 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2850 127),(R Z5819 u106 106),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3729,(R (R Z7763 u34 34) u98 98),(R u79 Z335 79)⟩,⟨Z1265,(R (R (R Z4982 u12 12) u76 76) u102 102),Z1265,Z1265⟩,⟨(R u44 Z2248 44),Z5368,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3013,(R (R Z6312 u34 34) u98 98),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z550 79),Z3884,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1421,(R (R Z5047 u12 12) u76 76),Z1421,Z1421⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5535 u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3197,(R Z6737 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4749 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u88 Z1650 88),(R Z5148 u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2670,(R Z5722 u102 102),Z2670,Z2670⟩,⟨Z3316,Z7008,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3577,(R (R Z7594 u34 34) u98 98),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1106 88),(R (R (R Z4934 u12 12) u76 76) u84 84),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5268 u84 84) u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u88 Z2892 88),(R Z5848 u106 106),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 Z386 104),Z3763,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1295,(R (R Z4999 u12 12) u76 76),Z1295,Z1295⟩,⟨Z2327,(R Z5387 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3057 127),Z6480,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4108 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R Z5065 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z5562,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3226 u94 94),(R (R Z6819 u34 34) u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z794 79),Z4789,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1798,(R Z5165 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2719 49),Z5750,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3357,(R Z7107 u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R (R Z7322 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z963,Z4863,Z963,Z963⟩,⟨(R (R Z1868 u98 98) u108 108),Z5192,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2776,(R Z5773 u106 106),Z2776,Z2776⟩⟩,⟨⟨Z251,Z3642,Z7684,Z251⟩,⟨(R u88 Z1165 88),(R (R Z4954 u12 12) u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2134 u106 106),(R Z5305 u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),Z6044,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3827,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R (R Z5019 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2354,Z5420,Z2354,Z2354⟩,⟨(R Z3118 u108 108),(R (R Z6558 u34 34) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z710,(R Z4615 u102 102),Z710,Z710⟩,⟨Z1514,Z5104,Z1514,Z1514⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5652,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3256 127),Z6920,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3510,(R (R Z7413 u34 34) u98 98),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1045,(R (R Z4906 u12 12) u76 76),Z1045,Z1045⟩,⟨Z1923,(R (R Z5215 u84 84) u106 106),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R (R Z5799 u102 102) u106 106),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3683,(R (R Z7738 u34 34) u98 98),(R Z295 u102 102)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z4970 u12 12) u76 76) u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2230,Z5353,Z2230,Z2230⟩,⟨Z2988,(R (R Z6130 u34 34) u98 98),Z2988,Z2988⟩⟩,⟨⟨(R Z485 u12 12),Z3864,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1393,(R (R Z5035 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2370,(R Z5490 u106 106),Z2370,Z2370⟩,⟨(R u127 Z3163 127),Z6713,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4737 u12 12) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5135,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z5700,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3273 63),Z6981,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z141,Z3540,Z7488,Z141⟩,⟨Z1076,(R (R (R Z4922 u12 12) u76 76) u84 84),Z1076,Z1076⟩,⟨(R u104 Z2013 104),(R Z5247 u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2860,Z5824,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z3735,(R (R Z7767 u34 34) u98 98),(R u79 Z344 79)⟩,⟨Z1277,(R (R Z4986 u12 12) u76 76),Z1277,Z1277⟩,⟨(R u44 Z2256 44),Z5372,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3017 u106 106),(R (R Z6409 u34 34) u98 98),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4052 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5051 u12 12) u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5541,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3201,(R (R Z6769 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z758,Z4757,Z758,Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5152,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,Z5730,Z2684,Z2684⟩,⟨Z3320,Z7032,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3591,(R (R (R Z7633 u34 34) u94 94) u98 98),(R u1 Z200 1)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R (R Z4938 u12 12) u76 76),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u104 Z2081 104),(R Z5275 u84 84),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 Z2899 104),(R Z5852 u106 106),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u88 Z393 88),Z3769,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1304,(R (R (R Z5003 u12 12) u76 76) u102 102),Z1304,Z1304⟩,⟨Z2331,Z5392,Z2331,Z2331⟩,⟨Z3068,(R (R (R Z6496 u34 34) u94 94) u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4116 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1495 u94 94),(R Z5070 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2526 113),(R Z5568 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3232 63),(R Z6836 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4799,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,Z5169,Z1809,Z1809⟩,⟨(R u113 Z2733 113),(R (R Z5754 u102 102) u106 106),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3375,(R (R (R Z7118 u34 34) u94 94) u98 98),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R (R (R Z7343 u34 34) u94 94) u98 98),(R u65 Z28 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4876 u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1893,(R Z5197 u84 84),Z1893,Z1893⟩,⟨Z2790,Z5780,Z2790,Z2790⟩⟩,⟨⟨Z263,Z3649,(R (R (R Z7688 u34 34) u94 94) u98 98),Z263⟩,⟨(R u88 Z1212 88),(R (R Z4958 u12 12) u76 76),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u44 Z2140 44),(R Z5312 u84 84),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2956 113),(R (R Z6062 u34 34) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3831,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R (R (R Z5023 u12 12) u76 76) u102 102),Z1369,Z1369⟩,⟨Z2358,Z5443,Z2358,Z2358⟩,⟨(R Z3122 u108 108),(R (R Z6563 u34 34) u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z719,(R Z4656 u106 106),Z719,Z719⟩,⟨Z1518,Z5109,Z1518,Z1518⟩,⟨Z2594,(R Z5656 u106 106),Z2594,Z2594⟩,⟨(R u127 Z3260 127),Z6930,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,Z7432,(R u1 Z92 1)⟩,⟨Z1052,(R (R Z4910 u12 12) u76 76),Z1052,Z1052⟩,⟨Z1944,(R Z5222 u84 84),Z1944,Z1944⟩,⟨(R u63 Z2826 63),(R Z5807 u102 102),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z299 u102 102),Z3697,(R (R Z7744 u34 34) u98 98),(R Z299 u102 102)⟩,⟨Z1238,(R (R Z4974 u12 12) u76 76),Z1238,Z1238⟩,⟨(R Z2237 u108 108),Z5359,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2992,Z6164,Z2992,Z2992⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3874,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1398,(R (R (R Z5039 u12 12) u76 76) u106 106),Z1398,Z1398⟩,⟨Z2378,(R Z5523 u102 102),Z2378,Z2378⟩,⟨Z3175,Z6719,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4741 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1618,(R Z5139 u102 102),Z1618,Z1618⟩,⟨Z2652,(R Z5708 u102 102),Z2652,Z2652⟩,⟨(R u127 Z3293 127),(R Z6991 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3557,(R (R (R Z7578 u34 34) u94 94) u98 98),(R Z163 u12 12)⟩,⟨Z1096,(R (R (R Z4926 u12 12) u76 76) u84 84),Z1096,Z1096⟩,⟨(R u104 Z2063 104),(R Z5256 u84 84),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z5833,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z364,Z3746,Z7817,Z364⟩,⟨(R Z1285 u81 81),(R (R Z4990 u12 12) u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5377,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u63 Z3031 63),Z6436,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4084 u12 12) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5055 u12 12) u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5550,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3209,Z6781,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z766 15),Z4764,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1765,Z5156,Z1765,Z1765⟩,⟨(R Z2695 u84 84),(R Z5735 u106 106),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3326,Z7055,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3598,(R Z7639 u94 94),(R u65 Z221 65)⟩,⟨Z1129,(R (R Z4942 u12 12) u76 76),Z1129,Z1129⟩,⟨Z2099,(R (R Z5283 u84 84) u102 102),Z2099,Z2099⟩,⟨(R u88 Z2903 88),Z5863,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3789,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u82 Z1316 82),(R (R Z5007 u12 12) u76 76),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2341,(R Z5400 u106 106),Z2341,Z2341⟩,⟨(R u44 Z3085 44),(R Z6532 u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z683,Z4151,Z683,Z683⟩,⟨Z1502,Z5076,Z1502,Z1502⟩,⟨(R u113 Z2531 113),Z5585,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3238 63),(R (R Z6842 u34 34) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u84 84),(R Z4819 u106 106),(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84)⟩,⟨Z1814,(R Z5173 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2744 113),(R Z5758 u102 102),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3393,(R (R Z7129 u34 34) u98 98),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3405,(R (R Z7136 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z917,Z4854,Z917,Z917⟩,⟨(R u44 Z1827 44),Z5179,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2756,Z5763,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z233 65),Z3614,(R (R Z7644 u34 34) u98 98),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R (R Z4947 u12 12) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,(R Z5291 u84 84),Z2108,Z2108⟩,⟨(R u49 Z2921 49),Z5872,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3811,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1324,(R (R (R Z5012 u12 12) u76 76) u102 102),Z1324,Z1324⟩,⟨Z2347,Z5411,Z2347,Z2347⟩,⟨Z3099,(R (R Z6539 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨Z693,Z4419,Z693,Z693⟩,⟨Z1507,Z5084,Z1507,Z1507⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z5601 u106 106),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3249 127),Z6878,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R (R Z7356 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z990,(R Z4887 u106 106),Z990,Z990⟩,⟨Z1912,(R Z5207 u84 84),Z1912,Z1912⟩,⟨(R Z2802 u102 102),(R (R Z5789 u102 102) u106 106),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z276,Z3666,(R (R (R Z7695 u34 34) u94 94) u98 98),Z276⟩,⟨(R u88 Z1223 88),(R (R Z4963 u12 12) u76 76),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u44 Z2152 44),(R Z5331 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2972,Z6091,Z2972,Z2972⟩⟩,⟨⟨Z465,Z3848,Z465,Z465⟩,⟨Z1381,(R (R (R Z5028 u12 12) u76 76) u102 102),Z1381,Z1381⟩,⟨Z2363,Z5462,Z2363,Z2363⟩,⟨(R u63 Z3137 63),Z6619,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4693,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1526,Z5115,Z1526,Z1526⟩,⟨(R u113 Z2621 113),(R Z5665 u106 106),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3266 63),(R (R Z6961 u34 34) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R (R Z7445 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z1063,(R (R Z4915 u12 12) u76 76),Z1063,Z1063⟩,⟨(R Z2001 u40 40),(R Z5232 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2846 127),(R Z5815 u102 102),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3706,(R (R Z7756 u34 34) u98 98),(R u79 Z328 79)⟩,⟨Z1260,(R (R Z4979 u12 12) u76 76),Z1260,Z1260⟩,⟨(R u44 Z2244 44),Z5365,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3006,Z6280,Z3006,Z3006⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨Z1407,(R (R Z5044 u12 12) u76 76),Z1407,Z1407⟩,⟨(R Z2397 u106 106),Z5532,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3194,Z6729,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4746 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),Z5145,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2666,(R (R Z5718 u102 102) u106 106),Z2666,Z2666⟩,⟨(R u127 Z3298 127),(R (R Z6998 u34 34) u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3566,(R (R Z7589 u34 34) u98 98),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z4931 u12 12) u76 76) u84 84),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u104 Z2074 104),(R Z5265 u84 84),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 Z2888 104),(R Z5845 u106 106),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3760,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1291,(R (R Z4996 u12 12) u76 76),Z1291,Z1291⟩,⟨Z2318,(R Z5382 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3050 127),Z6463,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4096 u12 12) u76 76) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1455,(R Z5062 u84 84),Z1455,Z1455⟩,⟨(R Z2503 u108 108),(R Z5556 u102 102),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3220,(R (R Z6808 u34 34) u98 98),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z788 79),(R Z4782 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1789,(R Z5162 u102 102),Z1789,Z1789⟩,⟨Z2700,Z5746,Z2700,Z2700⟩,⟨Z3352,(R Z7096 u94 94),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,Z7304,(R u65 Z19 65)⟩,⟨Z941,Z4860,Z941,Z941⟩,⟨(R u104 Z1851 104),Z5189,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2769,(R Z5770 u106 106),Z2769,Z2769⟩⟩,⟨⟨Z244,Z3618,(R (R Z7650 u34 34) u98 98),Z244⟩,⟨(R u88 Z1159 88),(R (R Z4951 u12 12) u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),(R (R Z5296 u84 84) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),(R (R Z5992 u34 34) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z429,Z3817,Z429,Z429⟩,⟨(R u82 Z1334 82),(R (R Z5016 u12 12) u76 76),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2351,Z5415,Z2351,Z2351⟩,⟨Z3110,(R (R Z6548 u34 34) u98 98),Z3110,Z3110⟩⟩,⟨⟨Z704,Z4560,Z704,Z704⟩,⟨Z1511,Z5088,Z1511,Z1511⟩,⟨(R u49 Z2546 49),(R Z5634 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),(R (R Z6891 u34 34) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3503,Z7392,(R u65 Z63 65)⟩,⟨Z1023,Z4899,Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R Z5212 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,(R Z5794 u102 102),Z2806,Z2806⟩⟩,⟨⟨Z287,Z3677,(R Z7731 u94 94),Z287⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z4967 u12 12) u76 76),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u44 Z2191 44),Z5339,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2984,Z6120,Z2984,Z2984⟩⟩,⟨⟨(R Z482 u12 12),Z3860,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1389,(R (R Z5032 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2367,(R Z5466 u106 106),Z2367,Z2367⟩,⟨(R u127 Z3153 127),Z6696,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4734 u12 12) u76 76) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5130,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R Z5691 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3270 63),Z6978,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R (R Z7452 u34 34) u98 98),(R u65 Z129 65)⟩,⟨(R Z1072 u81 81),(R (R Z4919 u12 12) u76 76),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 Z2007 104),(R Z5237 u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2852 127),(R Z5820 u106 106),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3730,(R (R Z7764 u34 34) u98 98),(R u79 Z340 79)⟩,⟨Z1267,(R (R Z4983 u12 12) u76 76),Z1267,Z1267⟩,⟨(R u44 Z2250 44),Z5369,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3014 u106 106),Z6336,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),Z3885,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1424,(R (R Z5048 u12 12) u76 76),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5536,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3198,(R (R Z6738 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4750 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1655 u94 94),Z5149,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2671,(R Z5723 u102 102),Z2671,Z2671⟩,⟨Z3317,Z7010,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3578,(R (R Z7595 u34 34) u98 98),(R (R Z192 u76 76) u84 84)⟩,⟨(R u82 Z1108 82),(R (R (R Z4935 u12 12) u76 76) u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5269 u84 84),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z5849 u106 106),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3764,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1298,(R (R Z5000 u12 12) u76 76),Z1298,Z1298⟩,⟨Z2328,(R Z5388 u102 102),Z2328,Z2328⟩,⟨(R u127 Z3061 127),Z6492,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4109 u12 12) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R (R Z5066 u84 84) u106 106),Z1491,Z1491⟩,⟨(R u49 Z2522 49),Z5563,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R Z3227 u94 94),Z6826,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4790 u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1799,Z5166,Z1799,Z1799⟩,⟨(R u113 Z2727 113),Z5751,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3359,(R (R Z7108 u34 34) u98 98),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,Z7330,(R u65 Z24 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z4869 u102 102) u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1871,(R Z5193 u84 84),Z1871,Z1871⟩,⟨Z2778,Z5774,Z2778,Z2778⟩⟩,⟨⟨Z260,Z3644,Z7685,Z260⟩,⟨Z1181,(R (R Z4955 u12 12) u76 76),Z1181,Z1181⟩,⟨Z2135,(R Z5306 u84 84),Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z6052,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3828,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,(R (R Z5020 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2355,(R Z5422 u102 102),Z2355,Z2355⟩,⟨Z3119,(R (R Z6559 u34 34) u98 98),Z3119,Z3119⟩⟩,⟨⟨Z712,(R Z4624 u106 106),Z712,Z712⟩,⟨Z1515,Z5105,Z1515,Z1515⟩,⟨(R u113 Z2572 113),Z5653,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3257 127),(R Z6921 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3515,(R Z7423 u94 94),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1046,(R (R Z4907 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1932,(R Z5218 u84 84),Z1932,Z1932⟩,⟨(R u63 Z2815 63),(R (R Z5800 u102 102) u106 106),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z296 u102 102),Z3684,(R (R Z7739 u34 34) u98 98),(R Z296 u102 102)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z4971 u12 12) u76 76),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2231,(R Z5354 u102 102),Z2231,Z2231⟩,⟨Z2989,(R (R Z6131 u34 34) u98 98),Z2989,Z2989⟩⟩,⟨⟨Z491,Z3866,Z491,Z491⟩,⟨Z1394,(R (R (R Z5036 u12 12) u76 76) u106 106),Z1394,Z1394⟩,⟨Z2371,(R Z5514 u106 106),Z2371,Z2371⟩,⟨(R u127 Z3164 127),Z6715,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4738 u12 12) u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5136,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z5701,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z6982 u34 34) u94 94) u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z147,Z3542,(R Z7567 u94 94),Z147⟩,⟨Z1084,(R (R (R Z4923 u12 12) u76 76) u84 84),Z1084,Z1084⟩,⟨Z2029,(R (R Z5249 u84 84) u102 102),Z2029,Z2029⟩,⟨Z2870,Z5828,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3739,(R (R Z7768 u34 34) u98 98),(R u79 Z346 79)⟩,⟨Z1280,(R (R Z4987 u12 12) u76 76),Z1280,Z1280⟩,⟨(R u44 Z2259 44),(R Z5373 u102 102),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3018,(R (R Z6410 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4057 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1442 u84 84),(R (R Z5052 u12 12) u76 76),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5542 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3202,Z6775,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z760 15),Z4758,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5153,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2687,Z5731,Z2687,Z2687⟩,⟨Z3323,Z7034,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3593,(R Z7634 u94 94),(R u1 Z201 1)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R (R Z4939 u12 12) u76 76),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R (R Z5278 u84 84) u102 102) u106 106),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u88 Z2900 88),Z5853,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u104 Z394 104),Z3771,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1307,(R (R Z5004 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2338,Z5393,Z2338,Z2338⟩,⟨Z3071,(R Z6503 u94 94),Z3071,Z3071⟩⟩,⟨⟨Z669,(R (R Z4120 u12 12) u76 76),Z669,Z669⟩,⟨(R Z1496 u94 94),(R Z5071 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2527 113),(R Z5571 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3234 63),(R Z6837 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u82 Z907 82),Z4814,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1811,Z5170,Z1811,Z1811⟩,⟨(R u113 Z2738 113),(R Z5755 u102 102),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3378,(R Z7126 u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3460,(R Z7344 u94 94),(R u65 Z30 65)⟩,⟨(R Z969 u81 81),Z4877,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1894,(R Z5198 u84 84),Z1894,Z1894⟩,⟨Z2794,Z5781,Z2794,Z2794⟩⟩,⟨⟨Z267,Z3651,(R (R (R Z7689 u34 34) u94 94) u98 98),Z267⟩,⟨(R u88 Z1216 88),(R (R (R Z4959 u12 12) u76 76) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2142,Z5316,Z2142,Z2142⟩,⟨(R u113 Z2958 113),(R (R Z6063 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3832,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,(R (R (R Z5024 u12 12) u76 76) u102 102),Z1370,Z1370⟩,⟨Z2359,(R Z5445 u102 102),Z2359,Z2359⟩,⟨(R Z3123 u108 108),(R (R Z6564 u34 34) u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4664 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1519,Z5110,Z1519,Z1519⟩,⟨(R u49 Z2597 49),Z5659,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3261 127),Z6934,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3522,(R (R (R Z7434 u34 34) u94 94) u98 98),(R u1 Z104 1)⟩,⟨Z1053,(R (R Z4911 u12 12) u76 76),Z1053,Z1053⟩,⟨(R (R Z1946 u34 34) u40 40),(R Z5225 u84 84),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R u127 Z2834 127),(R Z5811 u102 102),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3699,(R (R Z7745 u34 34) u98 98),(R u15 Z305 15)⟩,⟨Z1254,(R (R Z4975 u12 12) u76 76),Z1254,Z1254⟩,⟨(R Z2238 u108 108),Z5360,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2995,Z6168,Z2995,Z2995⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3875,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1399,(R (R (R Z5040 u12 12) u76 76) u106 106),Z1399,Z1399⟩,⟨Z2384,(R Z5525 u106 106),Z2384,Z2384⟩,⟨Z3177,(R Z6720 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4742 u12 12) u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1619,Z5140,Z1619,Z1619⟩,⟨Z2654,(R Z5710 u106 106),Z2654,Z2654⟩,⟨(R u127 Z3294 127),(R (R Z6992 u34 34) u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z164,Z3559,(R Z7585 u94 94),Z164⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R (R Z4927 u12 12) u76 76) u84 84),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u104 Z2064 104),(R Z5257 u84 84),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z5834,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z3747,Z7838,(R Z374 u24 24)⟩,⟨(R Z1286 u81 81),(R (R Z4991 u12 12) u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5378,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u63 Z3036 63),(R Z6452 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4085 u12 12) u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5056 u12 12) u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2454,(R Z5551 u102 102),Z2454,Z2454⟩,⟨Z3211,(R Z6782 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z767 15),Z4766,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1770,(R Z5157 u102 102),Z1770,Z1770⟩,⟨(R Z2696 u84 84),(R Z5736 u106 106),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3327,(R Z7057 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3602,(R Z7640 u94 94),(R u65 Z225 65)⟩,⟨Z1141,(R (R (R Z4943 u12 12) u76 76) u102 102),Z1141,Z1141⟩,⟨Z2102,(R (R Z5284 u84 84) u102 102),Z2102,Z2102⟩,⟨(R u104 (R u88 Z2904 88) 104),Z5868,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3793,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1317,(R (R Z5008 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2342,(R Z5401 u106 106),Z2342,Z2342⟩,⟨Z3086,(R (R Z6534 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨Z688,(R Z4215 u84 84),Z688,Z688⟩,⟨Z1503,Z5077,Z1503,Z1503⟩,⟨(R u113 Z2532 113),Z5587,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3241 63),(R (R Z6844 u34 34) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u84 84),Z4825,(R (R u82 (R Z912 u81 81) 82) u84 84),(R (R u82 (R Z912 u81 81) 82) u84 84)⟩,⟨Z1815,(R Z5174 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2745 113),(R Z5759 u102 102),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3394,(R (R Z7131 u34 34) u98 98),Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40488 ok40488)
