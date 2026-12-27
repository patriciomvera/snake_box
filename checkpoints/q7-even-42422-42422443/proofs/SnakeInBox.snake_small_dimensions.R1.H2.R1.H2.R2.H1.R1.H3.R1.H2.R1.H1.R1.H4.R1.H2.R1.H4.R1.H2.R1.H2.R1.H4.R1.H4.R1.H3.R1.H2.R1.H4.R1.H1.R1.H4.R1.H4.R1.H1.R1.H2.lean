import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s29825 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227987) (lf 6789203553321033809962) (lf 57349)) (node (lf 1826977) (lf 123151745138704) (lf 1826977) (lf 1826977)) (node (lf 14698537163) (lf 122606687084582) (lf 14698537163) (lf 14698537163)) (node (lf 16577880275) (lf 7231952413996934955016) (lf 16577880275) (lf 16577880275))) (node (node (lf 9739988966106397196292) (lf 3441021) (lf 8560235107285029503032) (lf 9739988966106397196292)) (node (lf 59926403915789) (lf 837768496938434584) (lf 59926403915789) (lf 59926403915789)) (node (lf 2007237) (lf 1044957719029415956) (lf 2007237) (lf 2007237)) (node (lf 17249018101) (lf 7231889365801174908940) (lf 17249018101) (lf 17249018101))) (node (node (lf 3422773267) (lf 1134996726765027356) (lf 3422773267) (lf 3422773267)) (node (lf 12416639157) (lf 123151745138732) (lf 12416639157) (lf 12416639157)) (node (lf 876645) (lf 1099000916571226162) (lf 876645) (lf 876645)) (node (lf 1153058960071049438) (lf 765693306687799316) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 10268893333) (lf 927851485340483656) (lf 10268893333) (lf 10268893333)) (node (lf 1614019) (lf 138550545711216) (lf 1614019) (lf 1614019)) (node (lf 13282196222757368004680) (lf 129757338239068) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326245) (lf 846774590507466788) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204359) (lf 3318163) (lf 8707709972986590625834) (lf 1204359)) (node (lf 1319065) (lf 1135007169977434128) (lf 1319065) (lf 1319065)) (node (lf 15839297676) (lf 1004411577682149384) (lf 15839297676) (lf 15839297676)) (node (lf 16712114419) (lf 7748515291257270468616) (lf 16712114419) (lf 16712114419))) (node (node (lf 2885804043) (lf 10939121680) (lf 1044938474623041596) (lf 2885804043)) (node (lf 11289920815357025861650) (lf 963853890657894424) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1761481) (lf 111057050353700) (lf 1761481) (lf 1761481)) (node (lf 16846315739) (lf 8707691942095406694412) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182728842672787832836) (lf 7516741676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064487979) (lf 1135017065582231596) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 1044957721713770556) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 7231970434992514236436) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 119859854573658) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 9298167921729048674362) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 7231754255613330292744) (lf 7181262891) (lf 7181262891)) (node (lf 3440943) (lf 1062950674377408548) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 9003074050948594499626) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 113257214492688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7583948873) (lf 882782499154460684) (lf 7583948873) (lf 7583948873)) (node (lf 8121147479) (lf 9003056017858387312648) (lf 8121147479) (lf 8121147479))) (node (node (lf 24740957888523) (lf 13087146000) (lf 9003074065242245660740) (lf 24740957888523)) (node (lf 103915996995733) (lf 85769423536156) (lf 103915996995733) (lf 103915996995733)) (node (lf 67626206978131) (lf 1004403883113906214) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658419772) (lf 945832893736435724) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268876933) (lf 10939662382) (lf 10268876933) (lf 10268876933)) (node (lf 1126003273486385306) (lf 12080513070) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7852564517) (lf 1099000917779185732) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 8560181044298291658772) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 981868287690473488) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486430125394151096454) (lf 9150593976835685220424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314358828) (lf 747672307484622856) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3391803) (lf 945864778902454308) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 3195253) (lf 846777891189915704) (lf 4764852231)) (node (lf 58827026571307) (lf 1135043453861691408) (lf 58827026571307) (lf 58827026571307)) (node (lf 12470404365078690807826) (lf 1004393986301149204) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2039929) (lf 846753699786424332) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 89620667007004) (lf 5301985295) (lf 5301985295)) (node (lf 65424767508503) (lf 9298059818845317169180) (lf 65424767508503) (lf 65424767508503)) (node (lf 1567305453124927516) (lf 1004418177033715754) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1056891) (lf 891794094777729044) (lf 1056891) (lf 1056891))) (node (node (lf 12282159251) (lf 878304194132918326) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 102266661896250) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 1044946171204460618) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 882796790993436708) (lf 3391773) (lf 3391773))) (node (node (lf 720662262378037388) (lf 3087368208) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 110514274869385) (lf 981902374027870294) (lf 110514274869385) (lf 110514274869385)) (node (lf 8657969257) (lf 7748380183268449107976) (lf 8657969257) (lf 8657969257)) (node (lf 3227975) (lf 1099005860212703268) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 90119) (lf 3359063) (lf 9002812842170206535722) (lf 90119)) (node (lf 1237135) (lf 102266661453840) (lf 1237135) (lf 1237135)) (node (lf 14698504331) (lf 127558314950719) (lf 14698504331) (lf 14698504331)) (node (lf 16309182643) (lf 828737104401334280) (lf 16309182643) (lf 16309182643))) (node (node (lf 9740205143287027277828) (lf 3383707) (lf 1098979471933538360) (lf 9740205143287027277828)) (node (lf 11068532865973856059404) (lf 98966247964696) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134154513055892) (lf 1099000914557960212) (lf 134154513055892) (lf 134154513055892)) (node (lf 9445854497302812360888) (lf 8560054939110678544396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403094675) (lf 13087703084) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 123157382692908) (lf 16711622839) (lf 16711622839)) (node (lf 843843) (lf 945857082321002552) (lf 843843) (lf 843843)) (node (lf 8658067553) (lf 6789203541226405904404) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715094446217) (lf 109964249923656) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 1008906379606097974) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 1062977070374420584) (lf 16712016103) (lf 16712016103)) (node (lf 3309863) (lf 945853783786012708) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3473761) (lf 8560172049193664806954) (lf 1335435)) (node (lf 352291) (lf 102262098051088) (lf 352291) (lf 352291)) (node (lf 7449731143) (lf 122604674056200) (lf 7449731143) (lf 7449731143)) (node (lf 16443662517) (lf 9002893888271801679880) (lf 16443662517) (lf 16443662517))) (node (node (lf 9597722763) (lf 100066497314832) (lf 7453376426261984362564) (lf 9597722763)) (node (lf 102816485367955) (lf 9298140881439586730008) (lf 102816485367955) (lf 102816485367955)) (node (lf 1843401) (lf 122609640030244) (lf 1843401) (lf 1843401)) (node (lf 16846119099) (lf 8560136003903971360780) (lf 16846119099) (lf 16846119099))) (node (node (lf 1243008891726479364) (lf 13087703086) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 94902964506261946789871642) (lf 117655261069356) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990851) (lf 1004411581708681284) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 846758099980615700) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 1117015865977405536) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 8043708267617806041160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 9002641686692668473352) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 909830483788398628) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 882803389674061874) (lf 10000343173)) (node (lf 1515687) (lf 1008923970718318608) (lf 1515687) (lf 1515687)) (node (lf 7583948817) (lf 945832893937762316) (lf 7583948817) (lf 7583948817)) (node (lf 7986798647) (lf 6936642381429482881036) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887652997286160605194) (lf 138546787147792) (lf 8560235117180634153034) (lf 9887652997286160605194)) (node (lf 134702591025301) (lf 1008905283047260188) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357895706) (lf 1004413778718703654) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 1044912086343974924) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12147990677) (lf 138549404860462) (lf 12147990677) (lf 12147990677)) (node (lf 68723570860077) (lf 1135017065582231598) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638241477) (lf 1004418178912763974) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 8560235087493820203028) (lf 3490065) (lf 3490065))) (node (node (lf 85837127537679366701088780) (lf 85764859985936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4899528773) (lf 9298276015816687157320) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 846751500763168776) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 945866977925742628) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 882806688208945208) (lf 10134560903)) (node (lf 128655344099490) (lf 8264843990133075312664) (lf 128655344099490) (lf 128655344099490)) (node (lf 14698602707) (lf 1004403881905946644) (lf 14698602707) (lf 14698602707)) (node (lf 70926621122665) (lf 945832893064970252) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1140973581) (lf 819744752848519196) (lf 1140973581) (lf 1140973581)) (node (lf 101717107957927) (lf 927827292662120476) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 1044957720505810986) (lf 778331) (lf 778331)) (node (lf 909407) (lf 1044916484390027284) (lf 909407) (lf 909407))) (node (node (lf 14429905047) (lf 100066497790006) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 1008919578309034062) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 1099000918181838922) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 1062940778772611108) (lf 3522845) (lf 3522845))) (node (node (lf 846764701413179532) (lf 109955994976272) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15638012101) (lf 9298167937122211463254) (lf 15638012101) (lf 15638012101)) (node (lf 8255348851) (lf 6936741458422261956616) (lf 8255348851) (lf 8255348851)) (node (lf 3162443) (lf 6936741474914936373286) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 828755796099006506) (lf 286739)) (node (lf 2214830097) (lf 119858847760400) (lf 2214830097) (lf 2214830097)) (node (lf 13624713357) (lf 74773166325768) (lf 13624713357) (lf 13624713357)) (node (lf 68727597867109) (lf 7231970428395444469768) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13490004101) (lf 3506559) (lf 7305793462074738245692) (lf 13490004101)) (node (lf 11142328850567594852390) (lf 7600959361861928157208) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248672278) (lf 122607492284452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 8707664920497642422284) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 107214866432044) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 100063074762796) (lf 12416622745) (lf 12416622745)) (node (lf 1892581) (lf 1062972119954849848) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 7231952420594004721684) (lf 17249050873) (lf 17249050873))) (node (node (lf 12416393353) (lf 1008919579315667022) (lf 12416393353) (lf 12416393353)) (node (lf 11953940559313576148996) (lf 9298059835337991585850) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241481) (lf 1099008066416705644) (lf 15638241481) (lf 15638241481)) (node (lf 3375405) (lf 1098976173398310948) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3162467) (lf 8560181056392919564330) (lf 1089541)) (node (lf 1466531) (lf 981894675969933328) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 1098953083654496264) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114405) (lf 9002902895471056437256) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476787339) (lf 109962102112272) (lf 8560199085085080240196) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 1134990677303492632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1646745) (lf 127558314950692) (lf 1646745) (lf 1646745)) (node (lf 68727732019293) (lf 8560172032700990390284) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10268876947) (lf 107214866432046) (lf 10268876947) (lf 10268876947)) (node (lf 103916399648923) (lf 1135026961187029036) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315726437) (lf 1004418178778546244) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 7305793440084505690132) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 1135043456478969976) (lf 14698373275) (lf 14698373275)) (node (lf 113812943986823) (lf 8043744296414825070664) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 6936642379230459625480) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 1098981670956531748) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3342701) (lf 9002902918560800620594) (lf 13221666949)) (node (lf 15637733513) (lf 119854284357648) (lf 15637733513) (lf 15637733513)) (node (lf 7584096273) (lf 1044912086343999500) (lf 7584096273) (lf 7584096273)) (node (lf 16712130775) (lf 666609716838957068) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537246853) (lf 89620398587928) (lf 9003056054142271029322) (lf 10537246853)) (node (lf 1098979476296319124) (lf 8264979100320919928860) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126021967331868826) (lf 1062972118746890278) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224653501) (lf 9003056020057410568204) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3691192343) (lf 109964250480712) (lf 3691192343) (lf 3691192343)) (node (lf 12685107381) (lf 1008926169741606958) (lf 12685107381) (lf 12685107381)) (node (lf 1099008067021611204) (lf 1044957722384859206) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3277077) (lf 1098959680724238356) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736230924) (lf 900805692213133328) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4899528713) (lf 981897975981359182) (lf 4899528713) (lf 4899528713)) (node (lf 7449731119) (lf 945830694041714696) (lf 7449731119) (lf 7449731119)) (node (lf 3178821) (lf 115454895603748) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 891813887463702584) (lf 11208417415)) (node (lf 33538124898341) (lf 98966247407640) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092909203) (lf 1004411578487455764) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950943288) (lf 1098955282677268492) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214731785) (lf 900827138327379996) (lf 2214731785) (lf 2214731785)) (node (lf 1107986675685277862) (lf 8265123215508996046876) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827035) (lf 1004403883919212594) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 6789149498030877360148) (lf 2105583) (lf 2105583))) (node (node (lf 31337759301641) (lf 900827140340645946) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515681) (lf 117659824685142) (lf 1515681) (lf 1515681)) (node (lf 15503777959) (lf 1044957723190165586) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 882798990016725028) (lf 3473695) (lf 3473695))) (node (node (lf 778267) (lf 7516553232) (lf 778267) (lf 778267)) (node (lf 1044945627757707400) (lf 1117012562409291866) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986896947) (lf 765686709618032648) (lf 7986896947) (lf 7986896947)) (node (lf 3293515) (lf 9002776811174164250662) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 7231970447087142141994) (lf 1204357)) (node (lf 6509830161) (lf 138550545711120) (lf 6509830161) (lf 6509830161)) (node (lf 13557596300) (lf 1004403881100640264) (lf 13557596300) (lf 13557596300)) (node (lf 1675405039932162148) (lf 8707709954294892953608) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1006739467) (lf 89620666875920) (lf 8707746011679214305340) (lf 1006739467)) (node (lf 63225878470707) (lf 8265069170114444247064) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577650887) (lf 107758515421220) (lf 16577650887) (lf 16577650887)) (node (lf 16980599027) (lf 7305739392490930634764) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 123156241842220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515673) (lf 927851479636181036) (lf 1515673) (lf 1515673)) (node (lf 1876131) (lf 945859282216828988) (lf 1876131) (lf 1876131)) (node (lf 2105569) (lf 828743701471100948) (lf 2105569) (lf 2105569))) (node (node (lf 6107144219) (lf 117660831318102) (lf 6107144219) (lf 6107144219)) (node (lf 1613957) (lf 8265123232001670463546) (lf 1613957) (lf 1613957)) (node (lf 7315742795) (lf 6272523563778688778248) (lf 7315742795) (lf 7315742795)) (node (lf 3506477) (lf 909828284765110308) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 9002956957358282653738) (lf 4630585349)) (node (lf 1315106069256880132) (lf 1135017065582231568) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998050958) (lf 1004393985764278284) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549813) (lf 1044909887320719368) (lf 16980549813) (lf 16980549813))) (node (node (lf 13624500363) (lf 119859854393360) (lf 1062957271447470148) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 1008892084880769052) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950489) (lf 134148203995172) (lf 16711950489) (lf 16711950489)) (node (lf 68727329366077) (lf 9002902897670079692812) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86321931657349) (lf 119859854393390) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001260109995) (lf 136347495825452) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 1044957722250641476) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 8560172037099036901396) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069845) (lf 98966247243792) (lf 51129237069845) (lf 51129237069845)) (node (lf 127007486173319) (lf 981894677446475848) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429788193594314408036) (lf 666607517815701512) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178809) (lf 1044942872669356068) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 1098976173398655026) (lf 1543577607)) (node (lf 127555698213000) (lf 1117015860944044048) (lf 127555698213000) (lf 127555698213000)) (node (lf 1728595) (lf 1098955282677751820) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 747674506507878412) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 981891931351760920) (lf 9003056058540317540434) (lf 3154255887)) (node (lf 31339772796967) (lf 7600959364060951412764) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 882798991828877354) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975676) (lf 801722100888141844) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10268893331) (lf 12080930928) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021045) (lf 138546787516462) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047274567) (lf 1099000917913403462) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 765703198936973348) (lf 3424537) (lf 3424537))) (node (node (lf 88521223348365) (lf 1008892084880637968) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259970569) (lf 9298167932724164952142) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211053) (lf 1098953083654012936) (lf 7584211053) (lf 7584211053)) (node (lf 3293509) (lf 127550328897572) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 3219847) (lf 7748542339243313807416) (lf 1122313)) (node (lf 59927477723179) (lf 83570400264216) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728661) (lf 1004418175557320724) (lf 1728661) (lf 1728661)) (node (lf 136905775554793) (lf 9002758782482003574796) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1812111379) (lf 1008895937198424092) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 9298167905236374257692) (lf 1515577) (lf 1515577)) (node (lf 8657838173) (lf 122607492628530) (lf 8657838173) (lf 8657838173)) (node (lf 2056415) (lf 6789167512429386874900) (lf 2056415) (lf 2056415))) (node (node (lf 10330320810210796666888) (lf 1008913531397734458) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 565315) (lf 123157382824032) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 127550328922204) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 1044928579017981988) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614215221262) (lf 102258474074128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175256455500754599946) (lf 1135030259722092640) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 7305712368694143107080) (lf 16577896691) (lf 16577896691)) (node (lf 3244369) (lf 7231970444888118886438) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90117) (lf 3277139) (lf 6936777505910978658346) (lf 90117)) (node (lf 1269911) (lf 7516569616) (lf 1269911) (lf 1269911)) (node (lf 15772278987) (lf 122607895044152) (lf 15772278987) (lf 15772278987)) (node (lf 16577880243) (lf 7305739390291907379208) (lf 16577880243) (lf 16577880243))) (node (node (lf 9740205138888510980100) (lf 3506557) (lf 8707809059874974351416) (lf 9740205138888510980100)) (node (lf 59927477723149) (lf 927840489486008344) (lf 59927477723149) (lf 59927477723149)) (node (lf 1613973) (lf 1062930883168428052) (lf 1613973) (lf 1613973)) (node (lf 16712114409) (lf 7305676342096147333132) (lf 16712114409) (lf 16712114409))) (node (node (lf 5570256915) (lf 10939121708) (lf 5570256915) (lf 5570256915)) (node (lf 12416639157) (lf 7516569644) (lf 12416639157) (lf 12416639157)) (node (lf 942181) (lf 1004410481391730744) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 8560054943508725055508) (lf 2105473) (lf 2105473))) (node (node (lf 10268893321) (lf 963880284506996808) (lf 10268893321) (lf 10268893321)) (node (lf 1630403) (lf 8265042165009354391606) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044872) (lf 134148203995228) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162407) (lf 882803388063301668) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3375457) (lf 9002857878166480322602) (lf 1335431)) (node (lf 1843361) (lf 927843783054671888) (lf 1843361) (lf 1843361)) (node (lf 1695823) (lf 909801897895477256) (lf 1695823) (lf 1695823)) (node (lf 136905641320629) (lf 882780299929878536) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 2885902347) (lf 13086605328) (lf 1062952873400959036) (lf 2885902347)) (node (lf 102816619602099) (lf 8265123213309972791320) (lf 102816619602099) (lf 102816619602099)) (node (lf 2040023) (lf 122609103093796) (lf 2040023) (lf 2040023)) (node (lf 16846315707) (lf 9002839847275296391180) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182728842672787832836) (lf 13087146028) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 67624059232299) (lf 1008919572671741996) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990891) (lf 1062952873400983612) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 7305757411287486660628) (lf 3227907) (lf 3227907))) (node (node (lf 10537361547) (lf 1135026963804553306) (lf 10537361547) (lf 10537361547)) (node (lf 56630687883271) (lf 1135009369001164858) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040960235) (lf 7748263089678137262088) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 1098979471933243428) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 7231952437086679138354) (lf 4630683653)) (node (lf 12282290311) (lf 1117005965339246608) (lf 12282290311) (lf 12282290311)) (node (lf 5302198289) (lf 1004410478438940684) (lf 5302198289) (lf 5302198289)) (node (lf 8121147447) (lf 666609713080860684) (lf 8121147447) (lf 8121147447))) (node (node (lf 24740957921293) (lf 136352529055760) (lf 7748542346939895201862) (lf 24740957921293)) (node (lf 134702859460787) (lf 900818891990171676) (lf 134702859460787) (lf 134702859460787)) (node (lf 51133398278171) (lf 1004406082137194534) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658288700) (lf 8560235083095773691916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12147957909) (lf 7516741678) (lf 12147957909) (lf 12147957909)) (node (lf 1126002723126591642) (lf 100063074762798) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6778560549) (lf 909835982755938374) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 9002902902068126203924) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569877) (lf 1008889885857349648) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466154191170060422) (lf 9298167929425630068808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484331) (lf 765686706262540296) (lf 16980484331) (lf 16980484331)) (node (lf 3440955) (lf 108857825738788) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764917767) (lf 3277173) (lf 8707709980683172020280) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 702645107706527768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470512451469747699730) (lf 1004396185324437524) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528440393833) (lf 882782497342259212) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706443) (lf 89620667023388) (lf 13892706443) (lf 13892706443)) (node (lf 30239992635415) (lf 7896134290838605381660) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846489067548) (lf 93464864456746) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1056863) (lf 909808493555646484) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 900827140072210486) (lf 14429642899) (lf 14429642899)) (node (lf 1135011022429913244) (lf 927851486481334344) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577798375) (lf 1044957722653294666) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 891803990382395428) (lf 3440925) (lf 3440925))) (node (node (lf 846764701413228692) (lf 12079955984) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15638012103) (lf 9298140915524447191126) (lf 15638012103) (lf 15638012103)) (node (lf 13577380161132323242088) (lf 9002758780282980319240) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260743) (lf 1099008059235991588) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 6936804527508742930474) (lf 155655)) (node (lf 1826967) (lf 109963242962960) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 1004379691844468744) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 8560117987306438590472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268778631) (lf 3408255) (lf 8707908139066776682552) (lf 10268778631)) (node (lf 11068532865973856010252) (lf 1135006072345427992) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1761367) (lf 122606686879780) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 8707628891700623392780) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 100066497314860) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 12080513068) (lf 12416639129) (lf 12416639129)) (node (lf 942187) (lf 945857083193573432) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 7231925398996240449556) (lf 8658034801) (lf 8658034801))) (node (node (lf 10268876937) (lf 1117002671837872200) (lf 10268876937) (lf 10268876937)) (node (lf 1459221259681833026) (lf 9298167919530025418806) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15638257865) (lf 1099005860212703327) (lf 15638257865) (lf 15638257865)) (node (lf 3326247) (lf 97862709297188) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3490145) (lf 8707746001783609655338) (lf 1597579)) (node (lf 417827) (lf 1135009369000722448) (lf 417827) (lf 417827)) (node (lf 5302181903) (lf 1044909887320743944) (lf 5302181903) (lf 5302181903)) (node (lf 139104933028069) (lf 7748524298456525225992) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403029131) (lf 107214597963792) (lf 8560181070686570725444) (lf 10403029131)) (node (lf 133602810945683) (lf 1008889886931681304) (lf 133602810945683) (lf 133602810945683)) (node (lf 2040033) (lf 6376095780) (lf 2040033) (lf 2040033)) (node (lf 9298289549712696230074) (lf 8707709956493916209164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1243008891927830532) (lf 100066497314862) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 94905178124558541550665754) (lf 1008926169741606956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 909834883244310596) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 8560136008302017871892) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 136352529055856) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 8265069196502723313736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 666607514057605128) (lf 16040943819) (lf 16040943819)) (node (lf 3195187) (lf 103360267517988) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 8560172053591711318066) (lf 13221568645)) (node (lf 1368201) (lf 117655261069328) (lf 1368201) (lf 1368201)) (node (lf 7584096329) (lf 1004418175020449804) (lf 7584096329) (lf 7584096329)) (node (lf 7986667575) (lf 7231790286609372577804) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887652997285959254020) (lf 878287699444989976) (lf 9002956974950468698186) (lf 9887652997285959254020)) (node (lf 134702859460757) (lf 98966516400156) (lf 134702859460757) (lf 134702859460757)) (node (lf 138003407855819) (lf 1004418176765280294) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 1062926485121892364) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12147925125) (lf 100067639058486) (lf 12147925125) (lf 12147925125)) (node (lf 68723570860061) (lf 1008919572671741998) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443613413) (lf 108858027245638) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 9002956945263654748180) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736280084) (lf 85764994203664) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 8043744299713359953998) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211023) (lf 882780298319003656) (lf 7584211023) (lf 7584211023)) (node (lf 3277117) (lf 111056849027108) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 8560172056890246201400) (lf 13355786375)) (node (lf 128654337392778) (lf 702645112269930520) (lf 128654337392778) (lf 128654337392778)) (node (lf 16309215443) (lf 1004406080929234964) (lf 16309215443) (lf 16309215443)) (node (lf 66528306077753) (lf 76971988254732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973577) (lf 878301993364799516) (lf 1140973577) (lf 1140973577)) (node (lf 100617327796375) (lf 8043744272225569259548) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 1062942977796333610) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 1062930883167944724) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7896026202252887867526) (lf 107214598438966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548473) (lf 113261778174030) (lf 1548473) (lf 1548473)) (node (lf 16040911015) (lf 115455097012306) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 801734195516096548) (lf 3359007) (lf 3359007))) (node (node (lf 270363) (lf 113254932512784) (lf 270363) (lf 270363)) (node (lf 13490495625) (lf 1008926170815397978) (lf 13490495625) (lf 13490495625)) (node (lf 7852679251) (lf 7231889363602151653384) (lf 7852679251) (lf 7852679251)) (node (lf 3195211) (lf 7231889380094826070054) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 8560118005998136262698) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 123157382692880) (lf 6509830173) (lf 6509830173)) (node (lf 15906463885) (lf 122604673597448) (lf 15906463885) (lf 15906463885)) (node (lf 13724936103172250681444) (lf 7453331357280361742344) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13490135177) (lf 3539327) (lf 7453367414664683094076) (lf 13490135177)) (node (lf 11142328850567594852366) (lf 8265042148516679974936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248573974) (lf 101159298072612) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 9002812825677532119052) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 109962102112300) (lf 12013756563) (lf 12013756563)) (node (lf 16711622837) (lf 900822184887795756) (lf 16711622837) (lf 16711622837)) (node (lf 1925349) (lf 1099000916973879352) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 7305739396888977145876) (lf 17249050849) (lf 17249050849))) (node (node (lf 6789122479188201341064) (lf 113260637323342) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1459221259480481796) (lf 8265069188806141919290) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016073) (lf 5460866824533992112136) (lf 16712016073) (lf 16712016073)) (node (lf 3391789) (lf 846777889042399268) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3228003) (lf 8707755008982864412714) (lf 872488965)) (node (lf 1315075282931302404) (lf 1008916274136809488) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 131405532684431) (lf 1099000913752653832) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712114357) (lf 909801897694150664) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624270987) (lf 109964249595920) (lf 945863680062013508) (lf 13624270987)) (node (lf 8929061901273753084066) (lf 9298275989428408090648) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2039961) (lf 129749620351012) (lf 2039961) (lf 2039961)) (node (lf 70926889558109) (lf 8707745985290935238668) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 99516339626131) (lf 109964249595950) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916399583387) (lf 123152819290156) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852597349) (lf 107758515617860) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 7453367392674450538516) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 702645106632753168) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007083520135) (lf 8265105225299742343240) (lf 127007083520135) (lf 127007083520135)) (node (lf 15772246187) (lf 7231790284410349322248) (lf 15772246187) (lf 15772246187)) (node (lf 3473719) (lf 891820483057057828) (lf 3473719) (lf 3473719)))) (node (node (node (lf 882786900221427845) (lf 3285391) (lf 9002920932959310135346) (lf 882786900221427845)) (node (lf 1515657) (lf 1117012562409111568) (lf 1515657) (lf 1515657)) (node (lf 1513271053890732104) (lf 1044957718492545036) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 16712130743) (lf 8559955859918876213260) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771370446980) (lf 98966986489880) (lf 1044950569250947154) (lf 85771370446980)) (node (lf 1098981675319574676) (lf 837755300114546716) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1126021967331803290) (lf 1098969576328912934) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139104664527037) (lf 9003074034455920082956) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838675991) (lf 119858848358490) (lf 5838675991) (lf 5838675991)) (node (lf 12685107357) (lf 123152819290158) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 1062958370959122502) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 8707908119275567382548) (lf 3293461) (lf 3293461))) (node (node (lf 86322065875085) (lf 927827290380009488) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 9150566958536455831630) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 74772964999176) (lf 16040943823) (lf 16040943823)) (node (lf 3195205) (lf 1044950569250865188) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 8560181064089500958776) (lf 13355901063)) (node (lf 24741897609229) (lf 900803493190008856) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 909808494965243924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 6272640659568023879692) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035172900632860393480) (lf 981870486713819164) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107986675685277846) (lf 981870488190664732) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827031) (lf 1004410480989077554) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 6936723450620822208532) (lf 2105567) (lf 2105567))) (node (node (lf 18143619751945) (lf 981886984287633466) (lf 18143619751945) (lf 18143619751945)) (node (lf 2105505) (lf 1008926175378800730) (lf 2105505) (lf 2105505)) (node (lf 9076870068535266164902) (lf 1062964968028889170) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 891806189405683748) (lf 3490079) (lf 3490079))) (node (node (lf 778263) (lf 136347495268368) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 1135026961187209306) (lf 1663051) (lf 1663051)) (node (lf 8255332435) (lf 8560054936911655288840) (lf 8255332435) (lf 8255332435)) (node (lf 3342667) (lf 9002812839971183280166) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3244381) (lf 7305757423382114566186) (lf 1335429)) (node (lf 10805813401) (lf 900819985864507408) (lf 10805813401) (lf 10805813401)) (node (lf 129755929673868) (lf 882780298319224840) (lf 129755929673868) (lf 129755929673868)) (node (lf 1675407238955417700) (lf 9002857859474782650376) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1812045835) (lf 107212852920336) (lf 9002893916859104002108) (lf 1812045835)) (node (lf 11289668611578869858322) (lf 927825093638864920) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14430036119) (lf 122608700391460) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 7748461250260765179916) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 123158389325868) (lf 1220629) (lf 1220629)) (node (lf 2039993) (lf 963880277192015916) (lf 2039993) (lf 2039993)) (node (lf 1925351) (lf 1004418178241675324) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 8560117993903508357140) (lf 3162371) (lf 3162371))) (node (node (lf 6107127827) (lf 1008926174237950042) (lf 6107127827) (lf 6107127827)) (node (lf 1630279) (lf 981886980865081402) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 6567671468958578475016) (lf 7315742763) (lf 7315742763)) (node (lf 3522861) (lf 945857082320945188) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1062942977796309034) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 963883575726948368) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071978770998018190) (lf 765688908842614796) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443547829) (lf 1062924286098636808) (lf 16443547829) (lf 16443547829))) (node (node (lf 7453250302387237781643) (lf 123156241842192) (lf 1098986069003305028) (lf 7453250302387237781643)) (node (lf 103916265447603) (lf 85769423519772) (lf 103916265447603) (lf 103916265447603)) (node (lf 1117015867253129368) (lf 134155384815652) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68727329235005) (lf 7748542315054057996300) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 99516339658901) (lf 123156241842222) (lf 99516339658901) (lf 99516339658901)) (node (lf 846779546229620890) (lf 138546787516460) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7315693637) (lf 1062957271447494724) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 8707745989688981749780) (lf 3178765) (lf 3178765))) (node (node (lf 51129505521685) (lf 837753097467133968) (lf 51129505521685) (lf 51129505521685)) (node (lf 127008023044231) (lf 9150566955237920948296) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429734148749317144620) (lf 8559955857719852957704) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277113) (lf 1062957271447273508) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 9003056040948131495986) (lf 2617319431)) (node (lf 1400875) (lf 1135030259721961488) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 1099000914021089292) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 765688905285795852) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239499) (lf 1008913529116033048) (lf 1099005860212703324) (lf 3154239499)) (node (lf 31339772796951) (lf 8043681221830785957916) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605853) (lf 1004410480452206634) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910140) (lf 828743699055018004) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10268893319) (lf 13087703152) (lf 10268893319) (lf 10268893319)) (node (lf 139100906021021) (lf 1008906384169500726) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 945866978798223434) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 801731996492808228) (lf 3490073) (lf 3490073))) (node (node (lf 103914654638229) (lf 85769423388688) (lf 103914654638229) (lf 103914654638229)) (node (lf 7047028745) (lf 1117005965339525198) (lf 7047028745) (lf 7047028745)) (node (lf 7584211049) (lf 6272640657369000624136) (lf 7584211049) (lf 7584211049)) (node (lf 3342661) (lf 129749620588580) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13745036271621) (lf 3375485) (lf 909828285973217336) (lf 13745036271621)) (node (lf 59926403964941) (lf 1116976278525018136) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443400389) (lf 81370236551188) (lf 16443400389) (lf 16443400389)) (node (lf 16712130805) (lf 6567806579146423091212) (lf 16712130805) (lf 16712130805))) (node (node (lf 3422724115) (lf 1008913529384468508) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 1116978477548830748) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 1044932977064927282) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 6936741465019331723284) (lf 2023663) (lf 2023663))) (node (node (lf 10330428900450345598996) (lf 102265521045562) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 581699) (lf 1117015864970772576) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820872) (lf 127558314950748) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227941) (lf 1062942977795899428) (lf 3227941) (lf 3227941))) (node (node (lf 1319067) (lf 109955994992656) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 9298276029010826690656) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 7748434226463977652232) (lf 16846332147) (lf 16846332147)) (node (lf 3260753) (lf 7305793449980110340134) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155653) (lf 3293523) (lf 7231925411090868355114) (lf 155653)) (node (lf 1269903) (lf 138546786975760) (lf 1269903) (lf 1269903)) (node (lf 13893197963) (lf 122608834625599) (lf 13893197963) (lf 13893197963)) (node (lf 16846315731) (lf 7453313342881852227592) (lf 16846315731) (lf 16846315731))) (node (node (lf 9740205143286557491204) (lf 3539325) (lf 1044936275599786040) (lf 9740205143286557491204)) (node (lf 11068532865973856059428) (lf 981883685014552600) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 2007189) (lf 1062972117538930708) (lf 2007189) (lf 2007189)) (node (lf 16712114361) (lf 7748398199865981878284) (lf 16712114361) (lf 16712114361))) (node (node (lf 5570453523) (lf 13086605356) (lf 5570453523) (lf 5570453523)) (node (lf 1515703) (lf 138546786975788) (lf 1515703) (lf 1515703)) (node (lf 876647) (lf 1004411580903374904) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 8707628896098669903892) (lf 8658067577) (lf 8658067577))) (node (node (lf 88520954912905) (lf 981894683016511560) (lf 88520954912905) (lf 88520954912905)) (node (lf 1663171) (lf 900819988549009462) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860028488) (lf 134155384815708) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3211559) (lf 891810587452260388) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3408225) (lf 7305793452179133595690) (lf 1597575)) (node (lf 303139) (lf 981886979388424208) (lf 303139) (lf 303139)) (node (lf 5302214727) (lf 945830694914506760) (lf 5302214727) (lf 5302214727)) (node (lf 16980549875) (lf 8560172030501967134728) (lf 16980549875) (lf 16980549875))) (node (node (lf 5033385995) (lf 12080930832) (lf 8707908141265799938108) (lf 5033385995)) (node (lf 100617462112403) (lf 981868289167409176) (lf 100617462112403) (lf 100617462112403)) (node (lf 1761433) (lf 115454224359460) (lf 1761433) (lf 1761433)) (node (lf 16846250203) (lf 7231970430594467725324) (lf 16846250203) (lf 16846250203))) (node (node (lf 1243008891927830546) (lf 138549404860460) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 32439015923739) (lf 113257214492716) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 1099000917242314812) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 7453331363877431509012) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 123156241973344) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768226848834) (lf 9298276008120105762874) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 630578720796672008) (lf 16846266603) (lf 16846266603)) (node (lf 3506479) (lf 882808885621522468) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 9002839868166017318962) (lf 4630814725)) (node (lf 15503646887) (lf 1135020364117164048) (lf 15503646887) (lf 15503646887)) (node (lf 7584096335) (lf 1004411577950584844) (lf 7584096335) (lf 7584096335)) (node (lf 7986896983) (lf 6272559594774731063308) (lf 7986896983) (lf 7986896983))) (node (node (lf 9887580933094851559428) (lf 138546786885648) (lf 8707908146763358076998) (lf 9887580933094851559428)) (node (lf 134702322573461) (lf 927840489754443804) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626206978123) (lf 1004410480183771174) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 8707809035685718540300) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99516339626117) (lf 13087146030) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548349) (lf 102262098051118) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 1004413780866187334) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 8560199058696801173524) (lf 3375377) (lf 3375377))) (node (node (lf 51131384569869) (lf 83570400100368) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 1117002666804641864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 801715503818375176) (lf 16980484325) (lf 16980484325)) (node (lf 3473723) (lf 1044943972181000228) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 7305793459875714990136) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 810733705034432536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470512453668770955282) (lf 1004400583371014164) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528440393785) (lf 891789696731217932) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13892706439) (lf 107212853067804) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 8043708243428550230044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 122606955757610) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 945837291111481364) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 981891933365026870) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 1008916279774150728) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 1062960569982378058) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 91265639432228) (lf 3473693) (lf 3473693))) (node (node (lf 846764701413228684) (lf 100059182366736) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490512009) (lf 1008923971792142422) (lf 13490512009) (lf 13490512009)) (node (lf 1990771) (lf 6567806576947399835656) (lf 1990771) (lf 1990771)) (node (lf 3293511) (lf 6567806593440074252326) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548871) (lf 3490135) (lf 7231952432688632627242) (lf 548871)) (node (lf 999887088542466190) (lf 113261777895440) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8634058124478159274122) (lf 666607518017028104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 8707691939896383438856) (lf 2007157) (lf 2007157))) (node (node (lf 13490004103) (lf 3441023) (lf 9003056044246666379320) (lf 13490004103)) (node (lf 61026049810447) (lf 8264979098121896673304) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426781003847) (lf 93464864047140) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615731) (lf 9002776796880513089548) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 107214597963820) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 138550545711148) (lf 16711622839) (lf 16711622839)) (node (lf 876579) (lf 1004418177973239864) (lf 876579) (lf 876579)) (node (lf 8658034785) (lf 9002812830075578630164) (lf 8658034785) (lf 8658034785))) (node (node (lf 12416393365) (lf 981897981551394894) (lf 12416393365) (lf 12416393365)) (node (lf 1459205866317692932) (lf 8265042167208377647162) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 136904835899593) (lf 1099005867393450088) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162411) (lf 1044932977064558628) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3514795) (lf 9002893906963499352106) (lf 1597587)) (node (lf 1368227) (lf 927851479636181008) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 1044957718224109576) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582645) (lf 8560181037701221892104) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476770955) (lf 102265520603152) (lf 8707755023276515573828) (lf 11476770955)) (node (lf 102816619585683) (lf 9150593950447406153752) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843353) (lf 14966030372) (lf 1843353) (lf 1843353)) (node (lf 2072701) (lf 9002857861673805905932) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657363) (lf 107214597963822) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550600218) (lf 119854284357676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 1004413780731969604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 8707709960891962720276) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 138549404860528) (lf 12550627467) (lf 12550627467)) (node (lf 118211393167559) (lf 927851481917931592) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 6272559592575707807752) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 1044938474622779428) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000375941) (lf 3260781) (lf 8707746006181656166450) (lf 10000375941)) (node (lf 1908903) (lf 1135024762163740688) (lf 1908903) (lf 1908903)) (node (lf 6510157841) (lf 76972190040076) (lf 6510157841) (lf 6510157841)) (node (lf 16712130803) (lf 7453151215494289850380) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887652997286160605188) (lf 89620398571544) (lf 1044946171204436042) (lf 9887652997286160605188)) (node (lf 846777897163571348) (lf 819740901605031964) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1126021967331868874) (lf 122606687322150) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 139105067180221) (lf 1098955282677727244) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6641530511650192507012) (lf 102266662314042) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723570745373) (lf 981902372551442478) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906676933) (lf 122608834805830) (lf 15906676933) (lf 15906676933)) (node (lf 3195157) (lf 1044916484390486036) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663781805736280076) (lf 98966515712016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 8265105228598277226574) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210991) (lf 891787497707962376) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 1044946171204288548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 8707746009480191049784) (lf 11208351879)) (node (lf 1053944578863022218) (lf 9150287705672744402968) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16309248211) (lf 882786897200971796) (lf 16309248211) (lf 16309248211)) (node (lf 70926621024313) (lf 1044912086343516172) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 18143082815497) (lf 837759151358033948) (lf 18143082815497) (lf 18143082815497)) (node (lf 135801968418983) (lf 8265105201110486532124) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 1062972119015325738) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 1098959680723779604) (lf 2105595) (lf 2105595))) (node (node (lf 1253401) (lf 1135007172595253302) (lf 1253401) (lf 1253401)) (node (lf 1548449) (lf 1135020367875637326) (lf 1548449) (lf 1548449)) (node (lf 16577781959) (lf 122609640112210) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 828755793682972708) (lf 3408159) (lf 3408159))) (node (node (lf 778273) (lf 119852807585808) (lf 778273) (lf 778273)) (node (lf 128106595131529) (lf 9150593986731289870426) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852679219) (lf 7453250292487068925960) (lf 7852679219) (lf 7852679219)) (node (lf 3244363) (lf 7305676356389798494246) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 8707691958588081111082) (lf 1106053)) (node (lf 2214797329) (lf 12080513040) (lf 2214797329) (lf 2214797329)) (node (lf 15906414733) (lf 1004393985495842824) (lf 15906414733) (lf 15906414733)) (node (lf 13724936103172250681444) (lf 846751502910849032) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 900803497552822404) (lf 13086515216) (lf 882808887232200764) (lf 900803497552822404)) (node (lf 11142328850567594819598) (lf 900803495874592792) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134471) (lf 122607894986788) (lf 14430134471) (lf 14430134471)) (node (lf 8255266875) (lf 6936804511016068513804) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161240211) (lf 109964249595948) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 1008908577555300396) (lf 12416622745) (lf 12416622745)) (node (lf 1990885) (lf 1004410481660166204) (lf 1990885) (lf 1990885)) (node (lf 2105597) (lf 7453313349478921994260) (lf 2105597) (lf 2105597))) (node (node (lf 1269787) (lf 1008923975214694486) (lf 1269787) (lf 1269787)) (node (lf 1646789) (lf 927843785336537146) (lf 1646789) (lf 1646789)) (node (lf 1117020816129425608) (lf 630578717038575624) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440941) (lf 882806686598234148) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3260771) (lf 9002902914162754109482) (lf 1409359877)) (node (lf 1315106069726666786) (lf 109958679560208) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1071978770998051014) (lf 1004384090159480844) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549861) (lf 9002920909869565952008) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476885643) (lf 113260637044752) (lf 8560235113882099269700) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 900805692213264412) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950537) (lf 129749620613156) (lf 16711950537) (lf 16711950537)) (node (lf 70926889492573) (lf 9002893890470824935436) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537312403) (lf 113260637044782) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393259) (lf 1117015860944044076) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258181) (lf 122608700588100) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 7748515297854340235284) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 83565836697616) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 963880278936961096) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 7453151213295266594824) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 909834881834975268) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3375473) (lf 8560235103986494619698) (lf 1105927)) (node (lf 1908921) (lf 1135026961187029008) (lf 1908921) (lf 1908921)) (node (lf 1513262256589701136) (lf 1062926485121916940) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 16577880279) (lf 8707529812508821061644) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 107214464548888) (lf 1098993765584699474) (lf 1171471)) (node (lf 1098981675520925844) (lf 9150422815860589019164) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9224371956382669815962) (lf 1099000915765919782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 747678904554389524) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3691175955) (lf 123157383241824) (lf 3691175955) (lf 3691175955)) (node (lf 16980091067) (lf 1135030259721961518) (lf 16980091067) (lf 16980091067)) (node (lf 7449944167) (lf 1062972120894373958) (lf 7449944167) (lf 7449944167)) (node (lf 3326229) (lf 9003056024455457079316) (lf 3326229) (lf 3326229))) (node (node (lf 103914386186389) (lf 963856087935844368) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047028805) (lf 1008919573745631310) (lf 7047028805) (lf 7047028805)) (node (lf 16040911055) (lf 1044909887320260616) (lf 16040911055) (lf 16040911055)) (node (lf 3227973) (lf 1062964968028782628) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 8707755016679445807160) (lf 13356032135)) (node (lf 59926403964965) (lf 981868287690637336) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728709) (lf 1004413777510744084) (lf 1728709) (lf 1728709)) (node (lf 13872496543863466164280) (lf 6936723446222775697420) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1204243) (lf 981874339434151964) (lf 1204243) (lf 1204243)) (node (lf 1107986675685179542) (lf 1008892085954936860) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827023) (lf 1004411580500721714) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 8707610881700160389140) (lf 2056439) (lf 2056439))) (node (node (lf 31337759285257) (lf 981891933633462330) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750106329248) (lf 119858847940698) (lf 140750106329248) (lf 140750106329248)) (node (lf 1908841) (lf 1098993765584724050) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 945849385739436068) (lf 3522847) (lf 3522847))) (node (node (lf 516111) (lf 138546786959376) (lf 516111) (lf 516111)) (node (lf 58829979639883) (lf 9298276025712291807322) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332403) (lf 8707628889501600137224) (lf 8255332403) (lf 8255332403)) (node (lf 3178833) (lf 7231952430489609371686) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 846770194608521258) (lf 1597573)) (node (lf 1319069) (lf 1008906378532012048) (lf 1319069) (lf 1319069)) (node (lf 15839346828) (lf 882780300131205128) (lf 15839346828) (lf 15839346828)) (node (lf 1675407239156768868) (lf 7305793433487435923464) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 2885787659) (lf 10939105296) (lf 8560199080687033729084) (lf 2885787659)) (node (lf 11289920815357227327522) (lf 9298086838244058185752) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798001593970114710) (lf 108858027065380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 828739303424589836) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944596496403) (lf 7516553251) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711622809) (lf 1008916274136809516) (lf 16711622809) (lf 16711622809)) (node (lf 1990887) (lf 122608163717180) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 8707691946493453205524) (lf 3187075) (lf 3187075))) (node (node (lf 6107127819) (lf 1008926176385433690) (lf 6107127819) (lf 6107127819)) (node (lf 47834058006599) (lf 9298140900131284402234) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960523) (lf 6789032397843495747592) (lf 7449960523) (lf 7449960523)) (node (lf 3359023) (lf 101161244229668) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 1098971775352143914) (lf 2483134469)) (node (lf 1368103) (lf 981897974504865808) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 1004396184787566604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513076) (lf 1098953083654471688) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1155085) (lf 123158389325840) (lf 8707908145663846449220) (lf 1155085)) (node (lf 101716973740181) (lf 1134992876326191132) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 1004396186532397094) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 909804096717406220) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537345173) (lf 123158389325870) (lf 10537345173) (lf 10537345173)) (node (lf 1126003273486450858) (lf 1135043453861691436) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7315693605) (lf 1062972120760156228) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 9002893894868871446548) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521677) (lf 900803493189845008) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466157489772093634) (lf 9298140907827865796680) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314407980) (lf 8707529810309797806088) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326265) (lf 1098986069003108388) (lf 3326265) (lf 3326265)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 9003074055346641010738) (lf 4764803079)) (node (lf 32438747504683) (lf 136347495825424) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618214931) (lf 81370236092436) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 801717702841630732) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723147) (lf 107212585173016) (lf 5301723147) (lf 5301723147)) (node (lf 65424767508531) (lf 8265042150715703230492) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057693) (lf 1004411579963850794) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703804) (lf 846758097832935444) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12282175639) (lf 138550546030716) (lf 12282175639) (lf 12282175639)) (node (lf 12685058205) (lf 100067638640694) (lf 12685058205) (lf 12685058205)) (node (lf 7449927751) (lf 111057050501194) (lf 7449927751) (lf 7449927751)) (node (lf 3522841) (lf 828753594659684388) (lf 3522841) (lf 3522841))) (node (node (lf 103914654638221) (lf 1116978477548142608) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490512069) (lf 1135020364117442638) (lf 13490512069) (lf 13490512069)) (node (lf 7584194665) (lf 7231871349203642138632) (lf 7584194665) (lf 7584194665)) (node (lf 3162439) (lf 134148203970596) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852209157) (lf 3391869) (lf 9002920936257845018680) (lf 40133852209157)) (node (lf 33538124849165) (lf 98966247424024) (lf 33538124849165) (lf 33538124849165)) (node (lf 14161584277) (lf 122605479362580) (lf 14161584277) (lf 14161584277)) (node (lf 16712130793) (lf 6789167508031340363788) (lf 16712130793) (lf 16712130793))) (node (node (lf 5570207763) (lf 89620667564060) (lf 5570207763) (lf 5570207763)) (node (lf 171527639580696) (lf 1134992876326748188) (lf 171527639580696) (lf 171527639580696)) (node (lf 140752589668512) (lf 1044957721042681906) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023647) (lf 7231889370199221420052) (lf 2023647) (lf 2023647))) (node (node (lf 10330428900450345598984) (lf 107214866874426) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 614467) (lf 1135030263480287328) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 129749620588607) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260709) (lf 1098971775351734308) (lf 3260709) (lf 3260709))) (node (node (lf 1319063) (lf 113254932529168) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 1135043453861691504) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 8560090965708674318344) (lf 16443662547) (lf 16443662547)) (node (lf 3162451) (lf 8560172046994641551398) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 548869) (lf 3342675) (lf 7305712387385840779306) (lf 548869)) (node (lf 1826971) (lf 100067638165520) (lf 1826971) (lf 1826971)) (node (lf 15772377291) (lf 14966030399) (lf 15772377291) (lf 15772377291)) (node (lf 16846315699) (lf 7748461248061741924360) (lf 16846315699) (lf 16846315699))) (node (node (lf 9740205143287027277830) (lf 3359103) (lf 1062950674377703480) (lf 9740205143287027277830)) (node (lf 11068532857727317475340) (lf 1008905282778824728) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16443285653) (lf 1098959680724262932) (lf 16443285653) (lf 16443285653)) (node (lf 17249018089) (lf 765688908641288204) (lf 17249018089) (lf 17249018089))) (node (node (lf 10134659219) (lf 12080930860) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 117659824472108) (lf 12416639129) (lf 12416639129)) (node (lf 942183) (lf 1004413779926663224) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 9002776801278559600660) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805780629) (lf 1008916280780783688) (lf 10805780629) (lf 10805780629)) (node (lf 1728707) (lf 8265069186607118663734) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 1062977062656868447) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260711) (lf 909824986230177828) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3440993) (lf 882798991627550762) (lf 1204363)) (node (lf 319523) (lf 1008908577555300368) (lf 319523) (lf 319523)) (node (lf 7449731147) (lf 74773166784520) (lf 7449731147) (lf 7449731147)) (node (lf 139104664576181) (lf 8707745983091911983112) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5033517067) (lf 13087703056) (lf 9003056046445689634876) (lf 5033517067)) (node (lf 133602945179827) (lf 9150566928849641881624) (lf 133602945179827) (lf 133602945179827)) (node (lf 15101255833) (lf 115455096930340) (lf 15101255833) (lf 15101255833)) (node (lf 16846250171) (lf 846753701934104588) (lf 16846250171) (lf 16846250171))) (node (node (lf 1243006692703223812) (lf 12080930862) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 67623924949035) (lf 1008923970718318636) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 891820484734795844) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 7748479269057321205780) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 123158389456992) (lf 14698127515) (lf 14698127515)) (node (lf 98530627489893313900199942) (lf 7896134315027861192776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726091) (lf 8707493781512778776584) (lf 15906726091) (lf 15906726091)) (node (lf 3522863) (lf 891816085010481188) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9002857882564526833714) (lf 9463472261)) (node (lf 1035927981061849222) (lf 981902372551442448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510206993) (lf 909804096918732812) (lf 6510206993) (lf 6510206993)) (node (lf 7986798679) (lf 6789068428839538032652) (lf 7986798679) (lf 7986798679))) (node (node (lf 9887652990688889487364) (lf 138549404860432) (lf 945866978596896842) (lf 9887652990688889487364)) (node (lf 103916265447573) (lf 981883685282988060) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608357357961242) (lf 1004411579695415334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852565098911132447113276) (lf 9002956940865608237068) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537312389) (lf 136350381572142) (lf 10537312389) (lf 10537312389)) (node (lf 33539064438813) (lf 1008916274136809518) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443580645) (lf 945864779774967878) (lf 16443580645) (lf 16443580645)) (node (lf 3440913) (lf 9002920916466635718676) (lf 3440913) (lf 3440913))) (node (node (lf 85835946946058649289785356) (lf 1134990677302771728) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1646665) (lf 1135017065582559304) (lf 1646665) (lf 1646665)) (node (lf 138554371817700) (lf 828737101985251336) (lf 138554371817700) (lf 138554371817700)) (node (lf 3506491) (lf 1062958370958917668) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 3342709) (lf 7453367412465659838520) (lf 9597689991)) (node (lf 102266058326154) (lf 8043483061248158040088) (lf 102266058326154) (lf 102266058326154)) (node (lf 102158438020456222074355730) (lf 828743699524943892) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440295481) (lf 909804095509135372) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 113259295359110) (lf 98966986522652) (lf 113259295359110) (lf 113259295359110)) (node (lf 93696104730989123407757334) (lf 8265069172313467502620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 1044928579018416170) (lf 794719) (lf 794719)) (node (lf 974943) (lf 81370034765844) (lf 974943) (lf 974943))) (node (node (lf 14429642887) (lf 1008913531129298998) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 109963243290696) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 1098989367538212938) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 1044926379994693668) (lf 3490077) (lf 3490077))) (node (node (lf 846763051944411276) (lf 102258474057744) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128106595147913) (lf 9150593984532266614870) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986913395) (lf 6789167505832317108232) (lf 7986913395) (lf 7986913395)) (node (lf 3342663) (lf 6789167522324991524902) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3539287) (lf 7305739408983605051434) (lf 155659)) (node (lf 2214830105) (lf 117659824472080) (lf 2214830105) (lf 2214830105)) (node (lf 15906463941) (lf 1004384089891045384) (lf 15906463941) (lf 15906463941)) (node (lf 68727597867123) (lf 9002839845076273135624) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268778629) (lf 3473791) (lf 9003074058645175894072) (lf 10268778629)) (node (lf 11142112669538808283150) (lf 837753101091291160) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12618104422856248672326) (lf 122606955348004) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615723) (lf 6936777489418304241676) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013723795) (lf 102265520603180) (lf 12013723795) (lf 12013723795)) (node (lf 1515701) (lf 1008906378532012076) (lf 1515701) (lf 1515701)) (node (lf 106994141370981130044981282) (lf 1044957721445335096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 6936804515414115024916) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805780617) (lf 1008919577168183374) (lf 10805780617) (lf 10805780617)) (node (lf 11953940559313576148996) (lf 900822187572265018) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016101) (lf 1099008059235991647) (lf 16712016101) (lf 16712016101)) (node (lf 3326251) (lf 1062947375842476068) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7748524317148222898218) (lf 7158066364012550996100)) (node (lf 1400995) (lf 963880277192015888) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 1062924286098661384) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028021) (lf 8707754990291166740488) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624254603) (lf 107214866432016) (lf 9002902928456405270596) (lf 13624254603)) (node (lf 133602945163411) (lf 9298167903037351002136) (lf 133602945163411) (lf 133602945163411)) (node (lf 2040009) (lf 127550328922148) (lf 2040009) (lf 2040009)) (node (lf 68727732084845) (lf 7305793435686459179020) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 99516071190675) (lf 102265520603182) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916399648939) (lf 1117012562409111596) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 945863680263340100) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 9002857866071852417044) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 138551552344176) (lf 14698111115) (lf 14698111115)) (node (lf 127007486189767) (lf 9150512912042392404040) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250187) (lf 6789068426640514777096) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 1062952873400696868) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 9002893911361545863218) (lf 13221601413)) (node (lf 12416508041) (lf 1008926169741606928) (lf 12416508041) (lf 12416508041)) (node (lf 7583899665) (lf 122604942491660) (lf 7583899665) (lf 7583899665)) (node (lf 16712130791) (lf 7748299120674179547148) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537246859) (lf 107212584615960) (lf 1098989367538188362) (lf 10537246859)) (node (lf 1098981675520925874) (lf 7379535384781250838556) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 999919527894007962) (lf 1044957720237375526) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 141304224719085) (lf 8707908114877520871436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237015) (lf 107214867431482) (lf 1237015) (lf 1237015)) (node (lf 1423205656064114732) (lf 1008923970718318638) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 16443547845) (lf 1044943972181205062) (lf 16443547845) (lf 16443547845)) (node (lf 3227925) (lf 1062930883168403476) (lf 3227925) (lf 3227925))) (node (node (lf 85837127663780156267462668) (lf 837755296490422288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7047028807) (lf 8265123242996786741326) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 909801896485879816) (lf 7449927727) (lf 7449927727)) (node (lf 3547567) (lf 1098989367538040868) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 9002893914660080746552) (lf 13355835527)) (node (lf 1053944578863022218) (lf 9297861658262689251352) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14698569875) (lf 1004410478975811604) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259515496) (lf 1062926485121433612) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1140957193) (lf 878304192388087836) (lf 1140957193) (lf 1140957193)) (node (lf 828762948696850582) (lf 963856089681149980) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1843423) (lf 1099000916034355242) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 6272640663966070390804) (lf 2105591) (lf 2105591))) (node (node (lf 13745439023113) (lf 1135014320695902262) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105533) (lf 1008923976355545174) (lf 2105533) (lf 2105533)) (node (lf 16577781927) (lf 1044950569250971730) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 846770192460890148) (lf 3440927) (lf 3440927))) (node (node (lf 221199) (lf 123151745122320) (lf 221199) (lf 221199)) (node (lf 15638012041) (lf 9298167939321234718810) (lf 15638012041) (lf 15638012041)) (node (lf 7986896979) (lf 7748398197666958622728) (lf 7986896979) (lf 7986896979)) (node (lf 3260747) (lf 8707628905994274553894) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 9002839863767970807850) (lf 1138821)) (node (lf 6509830169) (lf 136351522422800) (lf 6509830169) (lf 6509830169)) (node (lf 15839346884) (lf 1004400582565707784) (lf 15839346884) (lf 15839346884)) (node (lf 1675407239156768882) (lf 8560136001704948105224) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1138699) (lf 107212584452112) (lf 8560172059089269456956) (lf 1138699)) (node (lf 1466419) (lf 7896134288639582126104) (lf 1466419) (lf 1466419)) (node (lf 16577650899) (lf 122608163455012) (lf 16577650899) (lf 16577650899)) (node (lf 8255135803) (lf 7231952416195958210572) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 119857706909740) (lf 14161436819) (lf 14161436819)) (node (lf 16711622837) (lf 102262098051116) (lf 16711622837) (lf 16711622837)) (node (lf 1876163) (lf 1004413780195098684) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 7748461254658811691028) (lf 2105593) (lf 2105593))) (node (node (lf 3959660571) (lf 1008923977362178134) (lf 3959660571) (lf 3959660571)) (node (lf 1876165) (lf 8265105217603160948794) (lf 1876165) (lf 1876165)) (node (lf 1925227) (lf 6124949611188743929864) (lf 1925227) (lf 1925227)) (node (lf 3457325) (lf 891813885987192868) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 8560235099588448108586) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 1117002666804314128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 999912930287337614) (lf 122604942032908) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104664461493) (lf 9002956938666584981512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624369291) (lf 117660831105040) (lf 1044942872669552708) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 981870486713892892) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101141145) (lf 129757338239012) (lf 15101141145) (lf 15101141145)) (node (lf 68727329366109) (lf 8707754992490189996044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12147925139) (lf 117658683621422) (lf 12147925139) (lf 12147925139)) (node (lf 102816351084699) (lf 1135030259721961516) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 1044942872669577284) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 882786896999645204) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 83565970915344) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151111) (lf 8265123239698251857992) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930605) (lf 7748299118475156291592) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522871) (lf 107758314094628) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1006706695) (lf 3408241) (lf 9002956961756329164850) (lf 1006706695)) (node (lf 1908873) (lf 123152819290128) (lf 1908873) (lf 1908873)) (node (lf 1513271052682723344) (lf 1098955282677489676) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16577880247) (lf 9002677717688710758412) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973579) (lf 900827138058944536) (lf 8707908153360427843666) (lf 1140973579)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 1004406082405629994) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 765693303332306964) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5838921751) (lf 123158390014048) (lf 5838921751) (lf 5838921751)) (node (lf 103916399665309) (lf 136347495825454) (lf 103916399665309) (lf 103916399665309)) (node (lf 7986815079) (lf 1098987168514957382) (lf 7986815079) (lf 7986815079)) (node (lf 3375385) (lf 9003074038853966594068) (lf 3375385) (lf 3375385))) (node (node (lf 103914386186381) (lf 981870486713761808) (lf 103914386186381) (lf 103914386186381)) (node (lf 4899512329) (lf 9150593980134220103758) (lf 4899512329) (lf 4899512329)) (node (lf 131407344877774) (lf 1062924286098178056) (lf 131407344877774) (lf 131407344877774)) (node (lf 3260741) (lf 1098993765584617508) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 9002902921859335503928) (lf 7305658333200028598407)) (node (lf 33538124898317) (lf 1008889885857513496) (lf 33538124898317) (lf 33538124898317)) (node (lf 2007251) (lf 945837291984273428) (lf 2007251) (lf 2007251)) (node (lf 13872528070710259417144) (lf 8707610877302113878028) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1543675923) (lf 981891931620196380) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 9150593952646429409308) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 1004418177570586674) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 9002758786880050085908) (lf 2056431) (lf 2056431))) (node (node (lf 31338296188937) (lf 1008908582051905594) (lf 31338296188937) (lf 31338296188937)) (node (lf 1597507) (lf 1135026964945403994) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 1099000918718709842) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178789) (lf 93464662720548) (lf 3178789) (lf 3178789))) (node (node (lf 778255) (lf 12079972368) (lf 778255) (lf 778255)) (node (lf 12175328519692063694914) (lf 1117015860944175200) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 7231925392399170682888) (lf 7718199347) (lf 7718199347)) (node (lf 3211601) (lf 8707691956389057855526) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3293533) (lf 8560136020396645777450) (lf 1138823)) (node (lf 15100813469) (lf 100063074762768) (lf 15100813469) (lf 15100813469)) (node (lf 129755929673868) (lf 1004410478170505224) (lf 129755929673868) (lf 129755929673868)) (node (lf 139104933028083) (lf 7453367386077380771848) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033271307) (lf 13086588944) (lf 8560235109484052758588) (lf 5033271307)) (node (lf 11289920813158002606098) (lf 8265105198911463276568) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843415) (lf 122608834625572) (lf 1843415) (lf 1843415)) (node (lf 16980598971) (lf 8560117989505461846028) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944596496389) (lf 10939662380) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 109958679560236) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 1044938474623066172) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 9002839851673342902292) (lf 3195139) (lf 3195139))) (node (node (lf 6107389979) (lf 119857707090010) (lf 6107389979) (lf 6107389979)) (node (lf 56630687948871) (lf 1008908578629353530) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255266891) (lf 6936606350433440595976) (lf 8255266891) (lf 8255266891)) (node (lf 3408175) (lf 1044936275599491108) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 8707908131370195288106) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 1008919572671741968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6510207049) (lf 1004403881369075724) (lf 6510207049) (lf 6510207049)) (node (lf 2023543) (lf 8707908112678497615880) (lf 2023543) (lf 2023543))) (node (node (lf 24740152582155) (lf 10939662352) (lf 9003056050843736145988) (lf 24740152582155)) (node (lf 134702591025331) (lf 1008892084880785436) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 1004400584578973734) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 9002920912068589207564) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99516071190661) (lf 7516569635) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126003273486450842) (lf 123157382692910) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7852564549) (lf 1098986069003329604) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 7453376399873705295892) (lf 3260685) (lf 3260685))) (node (node (lf 33537050976269) (lf 927825091356721168) (lf 33537050976269) (lf 33537050976269)) (node (lf 7896134315035445444742) (lf 1008916275210747976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788191944845590572) (lf 9002677715489687502856) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359035) (lf 909835981346619428) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3178869) (lf 7231970454783723536440) (lf 2617368583)) (node (lf 25841543503883) (lf 138546787516432) (lf 25841543503883) (lf 25841543503883)) (node (lf 12470512453668972421186) (lf 122605478903828) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9150697582724241866934) (lf 828739301008506892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723143) (lf 1134996726496591896) (lf 5301723143) (lf 5301723143)) (node (lf 31339772698647) (lf 900805694897848348) (lf 31339772698647) (lf 31339772698647)) (node (lf 1567320846489067610) (lf 1004413778987139114) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153060609204256956) (lf 882786895388770324) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 14429659287) (lf 837769597188259894) (lf 14429659287) (lf 14429659287)) (node (lf 16980091061) (lf 1008908583192756282) (lf 16980091061) (lf 16980091061)) (node (lf 6912794663) (lf 122609103241290) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 846767993437601828) (lf 3375389) (lf 3375389))) (node (node (lf 103914386137229) (lf 1134992876326060048) (lf 103914386137229) (lf 103914386137229)) (node (lf 128106595147973) (lf 8265123247394833252438) (lf 128106595147973) (lf 128106595147973)) (node (lf 8657969261) (lf 7305658325498614562824) (lf 8657969261) (lf 8657969261)) (node (lf 3211591) (lf 1062977062656868388) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 945857082992246840) (lf 40133852274697)) (node (lf 59927477723173) (lf 83570400280600) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443400341) (lf 1044916484390510612) (lf 16443400341) (lf 16443400341)) (node (lf 141303956283625) (lf 6936741460621285212172) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570224147) (lf 107212853608476) (lf 5570224147) (lf 5570224147)) (node (lf 171531867463734) (lf 9298275991627431346204) (lf 171531867463734) (lf 171531867463734)) (node (lf 843877) (lf 1062947375842844722) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 7305676346494193844244) (lf 1958111) (lf 1958111))) (node (node (lf 84122774184073) (lf 1135009371618508858) (lf 84122774184073) (lf 84122774184073)) (node (lf 680003) (lf 136351522422896) (lf 680003) (lf 680003)) (node (lf 13282160193960349040712) (lf 129749620613212) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309861) (lf 828760191729549348) (lf 3309861) (lf 3309861))) (node (node (lf 1319055) (lf 119852807602192) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 122605479125012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 9002812823478508863496) (lf 16443662515) (lf 16443662515)) (node (lf 3195219) (lf 8707745999584586399782) (lf 3195219) (lf 3195219)))))))
set_option maxRecDepth 524288 in
private def p29825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f223dbc7cf0f6d1e9e3e787a68f371f3c3cd475d8f9e1d720fcc82d03f11d9e41687668f9b20b440a4749905a1d223adc82d0eb5004e3e680128f031f343c047438f9a1d0a39cc7cd0e711c9e4108726903f208440f474190421d02402c8211009216642d88588f47216c3d1479790b61e5a405c8711015218e43f887c8f8321fc3e0479390fe1e4a41ac88910691cae444872a902322244084809911220223dfc8890f7d1ebe44487ae90a7214c431481d90a620723e5c8530f951eee42987ba903721a440d47f990d21fe23f6c8690fd91cf6434873c8fef21e43fb483190ee20c238dc8770e351ff643b87fc8dd7223c375488b91261baa443c88b0dd520e644886ea906f22343754835910e1baa287c8350a1d20ce419850e906320c428747759072143a3b9c8370a1d07e63b981f88ee31dc40fc476f8eea07e23b5c76f03f11cae3b581f880271cac00947278e4e004a391c72300251c7e38f80128e371c6c009432986ca0ca2195c36506550cb61b2832c898f13a4263448f89d6123a248c4eb0921124e275849287f30df41fc43fd86fa0ff21fbc37d07ed11961bf846489f7139c27d51b1845e46c288ac4f12229468611791a0a3270c448c951858b4246128b2c60922c944be1bc912e847714f411d515786ca455a8a8c37b22a110f627a843c84cf08bc133426b845e09aa8e3c22f04d1133627884cc881b0e1420650e78462439a21bc4f5086d10d627a8434887713d421d4247845a091a158c23105610ad611882b488e70e1c23943c387060f0a24ec4f309390ae611882b8856708c415942b784620ada137c22f04dd0f161c183c487830e0c1e043bd87060ef21dfc383077d135627884d489a313c426844cf89e2133a269c4f109a513f627784fca35b0e0c8d6426d845e09b20f4c23103d147162a3863ca38705ec413875990e21d623b6c76d03f147060218390a37f04a48ded179072146ee28e863c901b20b440647b190e21ec28dcd1b50c3146de30c8391236b1f6443251b381f6468a8d8c0b104d546be3a98864a35b01d42b883c487230de41c851ab832e072a3b4c7cf0ed146a634f833ca34f057417751a5904e21be438886ea3470de4021812722f20e428d0c3850b6614b28cfc04d0b8146760fd820303251e3e3e6878ea337080410581928adf466c10d820303c515ae2b7856b0e010a7e115829ea337086c0c951998d3e0cfa8cbc71506e94656421873790421cda8c9c22106be0dd28c8c0d90529463e0d281e484db16cc05c826ca31b14d42c0426584520274132471d84f61c728c5c3d90a6a0e428c4c7070d85461e01f8392a30b08a40538264872714ec1c9471d8a76166c1bc8229013a00fc38e47d990421f628c1c0fd008244ac8c0d123024d1d4e41087529007089440188530efa08e28bfc54b0da618f28bec379038244bc8bdd15522f31f6c3aac7cd0ea91aae28d851d0d5545de28985150d551c6638c822306e945d638c84fca2e71c5436d51718b9a0da406c8292a2df21f443f8856871f0de429d838e8d7314e435c85bea2db1ea43a5516ba2ba1c443805169870613d427983c48f5321dc3d45167a2ce150429e90c0a2cf3eec29c8fbca2cb045c23942e586ce0b928b1c7310fa5458601c838e855f00bc87782af05e51e76444879ca2bf20943b0c87f0ec1457634d86990a59456e2d585d6a2b31a7436d482b905a20aa8abc697033e0caa0f4c609022e0ad20f3c1e703f607a28aac0fb0251454e29b8238a2a3157c03283aaa29f43848a6c08322171de4398c8790e6120f63e883908e431f4c390883d2215452e425877aa29320244448756a28f1adc2df51458066450e07780c6a2831f743e8438b86f20e2a89fc6b70c3508ee112803d050208ea89ec379072544ee2cd827b0b7544e606981d303b2083289bc38f0b7e44d63ea884b90d2212a899c1dd01a51ca63ec87290f1b1dfc87047258e4a218c30d471d84ca1e3438e87d1072544c632e816905e51fa63f488770fa108de01f822904e6150c11b4185830a05fc106512f8a7e010c1c9512d81fa04a2895c541047544a610981f909f61dac4448822a24f0dfc2f580fd08c9449609491238efa1d464298750a243031c22485baa23f1fa443b873aa23b19e433f8700a237054c320817d223319dc439c75b105a21ca88bc7af111221aa88ac69d09a1170605680d28b7b19f434387008a03170428085bca22716642df51118a661cc439b87210e522184421910f8c32442e2838580a1f714142bf47e5815a09aa083c109020e08323c1d10b0f051b7e13c8f768dbb1b7437686de8f1701cc0174007800e000c87d443989ea10e2396c72d0f151e263c488210fc9443643b87e88fbb1c743ee510b90ee20ea884c8770f19441e3ef87ea8f7b1cb43de51058e4a200a881c007000244062ac83a8a1ff160487ec72110791f7e39087dea1f716641fd50f98fda21a440050f78fd221dc423478590f21e123f8c7290fe143d60c6814ca1e721dc3c150f18ab61602877c16502c200ba876c15b02b200ba875c4f1080210e20fac1f503de1a4c19686c521d31efc444887aa1cf0af408582b4a1cb030c07950e383fa080c0f246138a6619ac30950e1844a08da86fc06d00e208321c6c3790719437686e90df006600dc72150dfa1ba36ac01e8d92a1bb00d401d80411b29) (ReplayFast.packedGroup 6 0x4c1e2a08238a60b442c870512381f6448a981c57100ea091a980c04102ea448a97fc6ad0c354bf629e90e12296444a97dc0450a864be6903913ca5ef1e0411c51218eee1dfc3bd910d0e82212c89083faa5eb027c3bf874101954bce2ac83a4a5e31254977c06b07854bb605385a107f94bae2f28464a5d31f6489e52e787aa0e4230ac77d10a61852972c1170c120ae296fc23325be031a971c23b0ef6212c29e85ba856717fc15952e1813a032a96fc73d0ef54b760568266a5b707040945123824e448c41652d980824b5e09392d5a24608e2969c4810d114b461e5855923194a5e0229296a59f15941e152cd950e2a1426b8a8aa5974b1411c52c990a61862963d0e1258b1864961c8530ef94b062f68618a57f0d943498834a57b4af495f8bab089228ca95fc451088a28b295eca35175a111c5df52bb808a1ca41c54a3ba576113421f8a3aa57729242218bcc88e311c424e46038c0e180a95cc6930d894ade15581190bfa0b4295ac04104654ace320815309254ac601b8541255f0214956d10b04714aae02d8039010a458c1c6478b841a04443c552a9873615d41f852a783621aa4268517d8e1245f2952c19725471a4c19552a1872a122294fc34d04ba485a94ec4dd03994a6e0a98641092120f6418883ca5330a5c30682d2a52f150c1c851f7869647da850c6b721414a563db882ea52743bc01782a505e54a4623b849ca51f112c21f8ae8a51b111456f528b977a112c5f952898426066426c91d3a3a613ea5bdc21316f50b9e17d81510c860b9a55ed2871662136455e528789ae137455b528582d21272537c4d714dd4a0e10b817c822b19043394111822a044410652818622064a93fc1a5068149f60d3840709a549ee06883990841489e03f9226a4f31c3c2db869109ae1b128f0c21d061e465a5edc26b0ba64782521ca4317ee29742238bda9487290c228844917ad290e52c8445148549b69368b38a4ef068c05dc0e3017549d612e91f4a4e7033c2028418a4e311445e0526f815a49aa936cb3508a227ca918d231072149ae2d4826a89931a5c2645269834a4662933d249036247ec1a051ef8d2e48ea5bdc1970d2e1364196923d039905061ca869d08022dec8ea84cd082e081423685c323de10da098c131028200ba932d10508c9498e02380d2a4c3152c31e525f80b6090292ec5b104dd496e34886c4a4b3012404a525782c20bba92ac10b056145f627d917d0d85494e3db888aa4a311cc24441f584ba07d2927c387070a133a91dc25d22e248ec196524d84ba45c2925c1a503c549262049247835e134a922c4010dda1bc4921c4d32483081421c523f8ed2073291ec7670f8d48ee3e0879ea3ef065c34991f7039948e63ac876aa46f01340695235840a134a919c7430fb548c62c0922fa1fa1f4a916c04922aa00ba915d17d09f547862d9843896f71a748f04a1796f6285a5bfc76103992dee5bf845116f621f6111887c8e271c4c27e51fb84d6099c2d991faa40b48141c85215832e4852914c1a1034600ba90ac34b2429489e0a8817ca44b068409a81e2a4471bbc37a86daa443195438046038c061c022e8c5d10525487e2c0921da1fa1de290dc6a70681173e1a585cea4331bdc1a05217832e4856349832ca42716a48e34139872a105a096c139025a00ba908c25d0659483e41b880b0925483638991c8a417069c8f0520981a2051c0f04849a1fa2122903c239240b1e043ed52038412064a900d0ef05e947fe35484d48c93055c24945cf8d26065c1b284dd0e12084c2738823104a1efc3b08863065a0cac0e581cd0d8a1b0c895809d0b3617b407d85bb108e44243d4883104c60a7c32485cf106907a60f48342a3fb20443af51fb8362134a8fcc7610ed947de36287698ed222128fac19f0d2e0cb2264c19f099147ce1ca841aa3e3057417a51ef875e14b28f6c15302f947ae2b28434a3d3069c26951e7817a16d421051e58ae20f0a8f1c19909b61a4426451e18802134a8efc53d050208ec8a585bea3bb086c09e81e08177101405d41ef90aa1e743df81ef052507d634986c503ea21ec3ce8292a3b710048ecc1b10d52134a8ebc395084147562e286350da9474e8af81cca3a3120421051cf832e07328e6c69d09a5472e38d87d0a393087c27e41ef83de0cb28c8c82b10b9462e88287d6a30713ec362917d90c620928bac7d90ee51e3e3c78774a2c320d4411515580ce01a410651538e4e1dca8a7c1f91071451e29f91b6a27f10bc1e251398e1244de26e84faa267045c30482b6a2571b0c29c86c4907b14fc41e5129809a44e2880c4e7225143961bc9136912700dc8a748918a7244fa447c539228d223610890e4911300e48c54269845a09a243fc369232121f6277917490f308948c1439386f20e4a43bc37922c121c6021917c90d30dec880485b808244aa416c22522a520860239132902b010c8aa47e5845e1f9214dc22b053508ce112823285270da414942638452098a1ffc37d07fd0e961bd83a487570dec1d542e786ce0b9a120c227048108fe113823e852b0da414a428f86d20a3a1fdc37d07f50a461b482908473089411c4235844a08d2150c22b05410a76115829c8f9f010c1c6446386fe118a1d3c37b074d0ea61bd83a888bf0dfc22f446786fe119a230c37f08c1132627484c88edf1f3c3b747c98f9e)) (q (ReplayFast.packedGroup 6 0x2b1c26e8b72945f1be410382970bda186c35686bb1a420d8c937834291e734e46c684f309e232042448043225e0e1c8b287db19fa1d54993474f8e9e23cc23b8d7091e712042428d7b0e7e358c25f8a65017a081c8ee8d39007e027c1be8a2f09e613c427a8c81038203f425888f315ca048c56d874b073a1c6c6a88055077d4b5603583e1077d46be077842514791d3e6bd874f007600fc8d78c808e9f36343a7848325aa11e46b852d59b1a34e429f913d0fb61ce43e887fd221a1cfc6b1809f14ca28bc2f584bf07f211945ce80f519fa050c0c6818b096230b496a8d51073a4c9296ac20b09e61bf427a91ad077a0bd428e82b48e9f32040e08cb10a824b54095473f8e9e35c439f847919014d4613d93508e7f4f5462984f309e20e143a78d7122ca33f427a873f1b12169c207840d1a7235ec013887108e617f46c6473fa7aa314c01d93d719d2027427984f1070a1d3c6b8916519fa03ec13d8d7b0382032c39f875102454f5627984f1070a1d3c6b8916519fa03ec2098d89082234e429d93d88e9f1d3c62984131b12104469c853b27aa320407e93d980864f2c89e53d58e9e314c2088d3914ca062c61683d709de13d425892bc8e9f32c49ea8d8927ae33a43a787410efe08ea9ebc4f109ea02e42d9840c8e9f00f43a78c8127aa3624140931727ae03bc61653d7831629929eac4f109ea169c207840d1a7202e401f8ce927a20e343ed878127a632c42a190e0a7a709cc65853d1881e28ee51d8d388e9f03f401d874f1b12103c69c8d7b0382048c3a887d7071a28ee1e383c9259a35423a7c03b01fa046c22c93cf147634e424081230e9e206c6c680bd0402081c27a8d7b03c21adc27192a114dd28ee01d80fd06fe28ec8c353cf838235ea9e6c043225e4f2e9be87da81bf007c06940dd81ba037c38d4121a5aa04829e4c4f309e24f02966c4f309e213d41de83bf0a36007c20651af890634e2542c6390db12a0e8d7861a94cb1be43798a65150a1b641af8a82953b0bcc17a82a7151709142964a8389de2a1c27a8a83088a2a22542cd7b09de13c49668d7b09de13c45338a651b1a2a2c54e8a85155d2a7627a84d7153a111c4e34a8b9af613bc2788a6714ca36345548a858d760d746904a659af613bc2788a65150a18e4533ca6715162a8c26e8aa89517136426d8aae950b2994100820706ba05240f14a659af613bc2798201040e13c45438a8509ae13645458a650c5a12142408477097632040f18d391ae20f1c36980fd2346362429e8cb0a78f121464045d181c217425f0d3c109112a861f293be952f01146584a3ba2f2048a517ca2f09622a5a517c4ef09ea13cc51d8a2f1766111c5d34a9f89de13cc27884f517be2f842228bca952f13bc27984f5152e2a7c2228aa0a78b04342394c0b9816314a9e1c7250fad4f061c391649817302c9e0853507221f6c3c08239186d311662291ad18714f060228c36981713cc27a83c707b20f2c6058c45277f01ac1df53bd8e121b229ddc6a903620d02947c5f50d260a828f2c07523c94a361ac919894df4a3c9468ad894cf299c5378a68a7730c2c17a516d81f617b4093916d05414ede1c593b5a45e15fa11fc065047d4ece1e78868a69f027c9a753b18502216a9d7c2731be94eb62858464a7570a0429e93a9a2420a0429e90e08f1b1d043c65121813e1664890539f8b524e7a9d3c56507814e6613e9398a74b0cbc13653a3a25a11943fe874aa74303141fc888f888e1382427c88f0382213c3a9912c8f5b20143d6539f865e09ba9cec69d09994e6e29b90e0a73306fc89290e0a72f14c49a19395a43a43829c9c09f018d4e462cc938f8bba16ea9c5c09f27154e362ac83d300ba0ea29c5c59907f5441e2ac83d3220d09962cd827b04c94e2634f86d6a70f156c92f53858e5a1dd29c1c55907a616029c0c3db26ff17742bf537d8eaa049a9bdd18104754de632e9284a6ef00f401b8da0a6eb1e143bc53738a864dc60228238a6df15042f68239053e1ea43bb53598a864d625cec10517394db62a1804521c14dae2a180450e531ca489e4b9d8bee119256bcb9d1742136456b536990a621329b3c1290ea21f5c89e405f844e028402f8012a6cb12fc232536387aa05d48d152f9808a4be29b0c05b07ae4cd29afd2f710cd4d7602d8084a6b719ac30c5355a6aa1f6a9acc04526af20b43bf87d925cd4ba6974877ea6ab1e044165353850243829a8c59b111d4d3e25f83fca6270f6c2ac805d26254d3611a914b0b75441e02e9106a69717742cc93498b764d1e98a8850a68715642ee9342a68b032c26d9112a6870f3c2bf5107884a0ea2881c7412289001e2128007220e440a9a0c5590afd21262988559079e17742bf88490b754cfe88683faa67b441c1fd533b81fa049a99cc6b721c94bf635e92fca66f1a0c2ca533580720e448b180828f1f16843c79184a66700e43ed87d30e7243f4042933185f64632997c7b10ed54cb687e857ca657042c15c532990e605ea993c0fb024d4c76022931d04714c9602e8084a64719ac50b5321808205d4957531f8a4618f298ec77925a343f4968531b808a48169028238a63301740ba8084a62f027406353158f024382989c869010611242bf5311806e20b2961d2c311214c3e90e857ea61b166c418530b8b420fea984c7770471487e29b921f1059) (ReplayFast.packedGroup 6 0x31e40b98c64874b11dc63c43a38eee317c1cfc537073b00f487042c5890a31f463a805f190a004c162877718be00f441642c5858a31ac13e8c5e858b1ff405e8201040e078463a8c7d02de0b0c632841908f631e40b9c4bf173905be36987fd221a0d8c23b8c79097e4d3c5ce85a118ca0cbc631405f813e004c298859902de31e423d8c6f007e44f43e887db0faa44343a1884b07fa017c1408c5e82df16641be934f221a1f448c380a5890231ba051c5ff02160b1415b405f813e4d12009ca970026314c02f8cb104e633a49eb841880bf028c052805f0026080410384f103c22ada052c4850739028e1ce93c700264f3c629405f9af62a5c69c801318a600fc02f80a3071a1f6c3aa839d09e613c425f8d71070e459423f8cfd190203ec96d40a39ac635ec0098c5327ae33a404e805f152e34e401f838d0fb61d0c0518c81014a362429d827b0b36032c26d90e4814b004c62993d719d2027454b8d39007e0e7439f816d09e213d42d393d3081a032c00b8027036a07140a682cb1a41028e0098c53152e34e401f81c127a64b8202fca971a72004c629803f073a11dc2428d711af6320425f81c11ac64f5c9e88ce91b1209ec97092330725004e54b8d39073a1cfc0b684ef09e612146408013078e12ec3428d0f02ea30b4051806b00bd028e2798013078e2a5c69c84f5077e017e1e48d5080272a5c69c839d090a32040218d7b071a1f443fe910d08ee35c407e805f0026358c050c4bf084a119428583f680272a5c69c839d090a32040218d7b071a017c3e987f70fa21ff43ed873f02de054c23b8d7101fa0de460484e527ae33a411480a3014a141c1d1839f08ca004c26180a10ede085c10a8454814b028c54b8d3909e2104c6c4853b27ae33a42cd8229073a11dc6b8816f090a32040218d7b071a017c24687d7103a1f4439f815301fa0de43068c0909de139427a83a5106217cc052817309c22f3c10781b901ba1dba0b9c4e509e213d427c883510d619bc0b98445175212bc5e9417397e212bc5dc40a589e213d4214817281472a5c69c84f10826362429d93d719d2166c114839d08ee35c40b784851902010c6bd838d00be12343e987f70fae20743e887fd01fa0de460484e509ea028c1d288310be6029427c8a83111605ce2ec8bd0814b13bc27284f109be2fac35a85d91115028e24685070aba0e7c23284c1111613e42ef845280bf1f6c3e8873f02de054c1ce8d7b08ee35c427984f51aa246b46678227014612fc1d28d630c8e017c4078492814713d42798d51235a333c11387d7103a1f443fe910d0fb61cfc0b78153152e34e41ce84851902010c6bd84771ae203f41bc8c0909ca119428585f30bde124c407880d00be358c1fb83fd01ba109c05288390ede13e410784e080bf13d427991ad199e089c39f816f02a62a5c69c839d090a320402184771ae203f41bc8c0909ca4f5c9668ce907ca017c616817300b61dbc0518012874b05bc1ce8d7b08ee35c454b8d3906f212fc22d8d6327ae104c6748d890b3614ec418416f952e34e41ce84851902010c6bd84771ae203f41bc860d0e7e302427984e509e213d45728d6327ae104c0578ce91b1210341c9851b153e1f443ed84c309821f743fe84630a0e17bc2fb8cfd14760e946a891ad22d24b34667806b095e017c616817502e605bc687876f057e21d433a8a16874b13bc27984e507560e94031806108522bac2578bb317ce2f942ef866f10de20da5d9c2170ede2a0a575c4ef09e62ecc2228bb494772a5c51d4ae5952e34e41ce84851902010c6bd84771ae203f427784f309e213d425f846117be2f2c88287d7087e0e3254bc48107392a0e21484f911152996032855f0751205e2f58a8322590e766c686f90de613bc27888171a720e746bd84751ae2104420a83951ac6362436a84bf0d6e213e9458bee873b205c69c8d8d14ca23cc6a88c5309e6080410384f109ea0fac23a84831af635c464081e10382213c6b184bf15ca2bac1ce8ada909f120c64084751ae235ec01d93d7081e33a46c4827b0b36213a532c8171a7230b46bd8c5309de080410384f5090632040f081c101de274c4ec843f072a274240bca9714c9204e10b870d09f6469433b44c78bda1d5429f8379102a03ec30d8619041e066494782a1053e136c263834b02a2204c40b87b10f921dbc173805f242d1dae27784f309ca13c427a8bdf179e055c94d80dd10161daa8e1c153042e1c248e184fa94cb363429f913d0fb61e0411c8cb08e9f198425d473f8e7e358c3a7859914ca34e46bd92651ae212fc96a91dd1b1a17ac232800f000a0ff43f48392a5ab166440091050fda1f5c1fe8003072547769e38a651a7249946b8874f008603f48ee52658e9e299469c84f309e20e1c8b28cfd08f2320402180fb23bb4f2c1c94a658902363423a8d710bd61cfc6b1848314ca35ec64087ef097e03f49324a6588ea35c42408d8d0e7e358c3a785b514ca1be437984ef09e212c46bd86d5097e1adc5178bbd087e2fba517c599097e0fda479c4f309ea4b523a7c74f11e6120469c48f38e9e1214640804311e644f42a18cb091e71d3c23b8d71090a320402180fd27951d3e6bd8d8d0e9e314c6c484151a7214fc4798cb1008a44f43eb88531b121d3c6298a65028604f439f8d6309de13c45178cfd279235c42f584bf0c36))) (q (q (ReplayFast.packedGroup 6 0x2940c68287014a0af417c93c9014a042c3ba80130a6e055402f8aa9107a0fd23bac0a500be1dd241ec10b27921be43798207009a104c0a681df06821b6415b85e5082a2bac68d837f10792bae27784f304e22bac5388b0716121aec8e1483d8a6e089468b8d150b42011441e4aeb84e22c321fac2250df21bcc61e8ce1009a17ac0a681df19ca1b6466b86bb08260fd466f4aa9814a042c10082070b5249bc8e3826b065e005c5e547759816120c62143f586fa13c427a861b16ee2db442f83f510610a1e05293c905f205542da805f00261be437984ef09e613c461b8cbb1952104c651859d0eea096c2d480ad04de0cbc64b818d195a1b6425f86bb16622f8c5f78aa9050e054c10b817b0eb61e622cec4f309ea16723bac4131946323c2d082290a664f2465485eb06fe013415e810b0eea1cb45758bd383be43d2575c2bd02161be4103834124aa0adc16b82e90a3a322c120805500ca45a464f4ae389e613d49df43a5806e016c9574155890a0296009805f186a029464283a502aa2b8a1d2c05f186a0294642801318be0e94571c41518dd0e9629b931a814b004c62f853700be30d457580a519120e9463a93d70822318c637827518fa0f540229338874b317c11280a5002614dc575886119122b8c1be8833109617742dc86b718f9029600980a507492f4627884f5015e1032575c5990b3631d49eb8c62814b055405243a5874a317c02f8c35002613c427a8aeb18de31f42088c75097e17745e88bb9084a0f746384aeb8a6e218402283910fa643f49bf4ae389e613c42f585ed18f24f046324a97845214c498647f19b22361435e8d248e3b2f4c57e46b58a6a0e2c3eb87d310a643f4887405f80be4f5c571871d081e317c35a8c8f0fe213c427a85a7081a025c207801319362a5c3ed87d30e8643f46169317018a09dc0da83d50a6a13c427a85a7081a009c00b8c13192e062c575814d192a0b041658c91197617b433591b6985b0f5429a820b09de1bf427a8c130316092c1298c2d19160bd464a844908a2156c5c39331153130b6125857f0ab6322a3f8c0ef0fe12ffe13b81c501951fc627a840f002613cc3f88c9b07aa4b9c3e887db0fa61f7439c90fd2626020c64f805b235a322a38ec71d15c6317a38ecbff15c6017c00993d7191e32b438e848319351c762cd827b013a14c41bc803f185a32ec23c8ca9230e1c743e887db0faa0c7c3fe87431096028c06585bf1922136c5ce4c6ba45e4632629c4851a8130b61bc9351226a461a5ffcae3196d2ece2f5935a975b17ac30c4ae380be004c5718bb3190a13d429b93d7175a2ffc01e84ef21c21dfc3ec83911a7a0e5495e4c09804e05325ffc3c7259a35541e584831a792f9e02d889282ab05541e58c70979707940a64bb380be2b8c5e58bb297a72fcc26c8bf89797004c2cd93d7175a14dc9c7803d0a6e2f2a5dac4db250e2caa5d9c05f15c64f5c01e8bad19da004c6728bb30a6e17745da8501179721443c09352976b13bc27884db09ba2faa5d9c03d0a6e13c427a8bb30efe1dec3a0884b0196025c2068597271d2ece01e853726a52eb6140827319d92b8e01e805f15c609cc0098537081e4f5c9ab8cda95d713c427a85a7081a009c00b82c721e92b8e01e80130a6e2bac3ed92e715c52bae01e80130a6e4c52571c4f100be13d42d3840d012e103c01e80130a6e1e34323803d0a6e031c5718aeb261e4382575c4ef09ea2b96221844d16452b8e27784f508921144591439f84fa0e7a55bc10b02992a862128a64953f0f6443b4a978a6a4b9a541c3d92665001e1e780068fe314dc29a8c9a8d6b00fc64d46638b5209ba2cfc5a1106116762ad85590a1b322c8d68c9e898b064425d448f872a2eb223fc30f06e9055627984f5078e0f641df806b181d03b63b0882509f5017e05e801309e6080410384e509ea017c23f8c7d18ea2ffc0f08c8906fa027c29987f118de00fc89e87d10fb61f4c879910d0e721d0c87e8861091e0ff4286859d0b3e131463891ad0cea3184607805b07b203b438d918d010a09040aa86630cd619a435a817a898b322463e8c6f0a6600fc89e87d1221a027c05e8201040e0784247842507f1123e4308533007e44f43eb88530fa21f741be8bff09e6139427884bf098a31e41c3916518ca08ac2f692c10cc619a4418859d07ea20e44068a83091e12441e5806307512a0e27784f309ea2f3426c8ae290c313cc27a855b0ab231848d68c708fe3004c23a8c79097e13c44308a3b18e223cc60783db0fe128ee27884f5079e10945d4486189e213d41ee83eb18e246bc60747f181de28c239fc4f309ea156c2ac8cc9235a35120dec75702f903b601f81bd01da031235ac75d111519d627984f51541004625f837d269e1fbc3f891050ee60044232464789e613d42ad85590be733148d68d288bdf0e6c1f8455da1fe218227cc4f309ea33548d68d58898313cc27893c4891b042c15b447f8906109e05e8418874730a44798d4c858b33348d68d4c82df16a42e3405f817a004c1008207090a31f463a81e1013e017c64282c50746109c23d8c6f0a6a00fc89e87d10fb61d0c06581c502de31aa213cc7d017a080410381e118f212fc27784f1156e2cac0e2928718d61b4c59843a3813e0e8c3fe8c5f0a6e00f41cf877f0e821f64065913d038a31bc635847b0586) (ReplayFast.packedGroup 6 0x325a0ddc103079614d42ba8485014a010c1c887d321fa4d0a050c5750142029402f8c39191611e46658537044a040c1bd82870af633542f581bb090633141e5850907221f443fe8831199a165c5988bd119a2332407f8173197d06ee2bd8cd50aea02840528c8b0a6e06ec081457b8aea02840aa41bb998219ac98e848319890286666874f0376046c24481030e9e33141e585090a6a0e443e887fd221a06ec66586470af60284664457b8376332c3a78cc50a12040c1e5853507221f4488687fd0fb61d0c3ba87d510961f4c87e837b050e4f5c2098bd1197a33442cb85130a462a5c2ee85b90bee15ec35686bd197e198466182c30c791dd63238c3903821dac66493d7197a4b841398c8a8ed712fc9d6934e8e9f06ec6658481199a046c0818201040e0f3c3a78cc9082230e40f081c109de13d41ca8a6f15b91d3e27884f5084a12fc9508ba8837706ec23a8cc483771d3c1e3810306f614d428483910fae214c3ed87550fa21ea427984f1070e459465f822b08b2191c60084e508ee333466a85ed03751d3e0818475198a14d428483cb08ea331427984f1070e459465f864709de11dc66a85ed234646dc0b6874e8c8f13cc27880fd01f6332c9e08cbe8b3b009c00c80d28a1b136c5764509808a322a191c0352631040e08182e8837720548db91a30c360a7c0dc81bb098e13743b542e989e613d428641038aea0c8c052810308f21dd2081c5750646017c081850905d200dc29b8225050e0dfc55484f90bd6191c2ce8831261116762cb8bd10b3a3512323c37f064615d402f81030a120ba427984f5235a191c5e5877f0fb222225e5c50926220ba2444c889082a17ca323caa909f217ac1bf85750646017c0818537044a0a1c6688b31106220ec3234b318b2e16645e88cc895530c8c3b946478a120ba429b8287270233422f9c4f309ea17ca191c3230a120ba4980864704920622191c0fd01f62aa43ba86090645191e66383830a120ba401b853704721de487e877d10a61dfc3ec84ef09e64c0496b818902da2cc41e384bb0cc21a1427c86470c312cc614384ef09e60e442c08cc50cc20f7425d4b0d8a6e4c0400593208a1319d42844b07a61e08e2575c04127312aa627984f101ea03f42398774907b1b4c2e3466983be48da323c4f309e217ac2f6877522ca0c8a2cec5a10fca33722bbc04104710c8e27984f506450a1e2ac855b0aa615d414385770c8e2bac663824f05d2167424180a48b3b15642ad883d09f215dc3238aa90aae155427f850709ca00d42ce82390eee1dfc3be87fd0ea6214c33484750ee919a607e8463024e119430c861b02a619a4348920e95d713cc27a83dd077920f62bb84810c8d15de2bb804309fe0f541c887db0f0220f2554c4f309ea30148d68c008aef15642ad84ff0aea02942ce8485008a13e490284ff0a0e15dc965474d8e621d32430c041024d1cfe3ea83f5909616e2191ccf5235a32fa143c55b0ab2062419193c907ea0ba414380350eea03f439f477589e613d466591ad1a910a1e14387738aea0552143c55b0ab2062437986fd0aea13e4344866b142e1dcc0528143050d1dce2ad8559031213e433586f30dfa15d434483f505d213bc279811b006a05d48cd84bb0e7e0f1c005911101090fd62ad8559031213fc28386f309de13cc37e857507ea21843b98775155213e4344866b09760f1c1f591b70c8d2aa61fa88610ee613fc240864725d21dcc27f883d847216723bac3232792156433a8d4907ea21843b980fd0ab6062427f816d024e1d443a987d710ca1dd427c848125ce191a3bac4ff0a0e4d6a1fac18b050d0c8e1fa886106461dce020859c86470c8c2ce473f82ea15642ad84ff0a0e4d8c09386470ea61204432935b09f10c8e1fa88610ab615640c484ff0aa613cc27a82390efe1cdc39f91ad0cea30540ba83228e7f156c2ac818907ea218467a80fb0e7e4c04174473f8ab61564284c24b198d0fd610586fd05e6156c2ac84ff0aa61674143816d03160ba401b82390efe1cdc1918cc707b6021402a8246864713cc27a83bd22d20f1c02a808485d313cc27a8c21235a3052143c4850aea16742ad8559031213fc28386f309de13cc37e84f90d1219ac25d8483078e191c02291b6831313cc27a8d05235a3302081c4f309ea311207fc05f002613cc27a81890ab6156462280130312156c0aa855909f2155c2aa85070a12154c2828287014a0af4085804d08261cfc1fa8bd30a6e089415e93c90df2081c272834124aa0ba46008ccb198e32f46619169014e09c402a806b182a08d401b87770efe1df439391090e6e214c07f8103230a098c04280830646036410a876f111619a430c43f58026156c2ac85090aa614dc3ba8cc722d201ac60a803704721dfc3ec84151112191a0c4c013050e14dc05282bd02164f240aa805f07ea316c6bb804d082635a441e8cd5031205340ef8d85097e49bc69293c91aee0dfc11286f9040e33bc1a085a104e20adc2f288310ee61ddc402859fa1c200142324189882635a49e48d7706fe14dc112816d031230cc01b805b010a1cbc879938705ae439c93785e50b3e33ba41ec4131ad24f246bb837f009a004c29b8225057a042c37c8207047a0ba43ba84f921ce495467783410bca16840ef824f10620534619872f02da00dc992477585d2439c29187e487eb)) (q (ReplayFast.packedGroup 6 0xc0c973816923464b2c545478d84e61e328ccd1a9261a46623b4c693032e1da29dcc6f703521bfc1a147698ed21b129d8d13326f14eb60328240a74f05240f3539989b2295289bc705226d1ece3d187b2a7230ec41f8538f868212329c3c6ff005d4cc61519331067d4e060238094a6ff0edc03b537b876201da9bbc1fd05e948ae153860aa35f137491546ff8dfe043c8d74d7b86ca35ea9b2c5ff05694d8e01b936ea527316c949535b838203229abc54925a94d4e011801f002a090c8778076855f316c1575351815602a4106534d809e034a9a2c5ad04d54d0e05a820ca673086c09d83150ade078c047808b0342068c017823105994cce14b9156a663080c1794d7b89ce35ec61a532989b2066488041e9a54e47ec0f440ed89ba03b467b531d8b5a471a98cc64102a64ca433b531587d6105a987c51d0a46175a6a2c33d1a8a0cfa986c1ad04d54c163e3832aa60311b420084cca5d701340a652e98b46171a973c22d04620bc296dc5ad0fc94b5e37b86f10db14b562b08594a59b00dc8a68cd69843175461048cf80ae020a466c8cd119e14b248dc919123614b2965c2a705e54b06073820c93d727ac21f89e88ed31da40e552bd8f821db22f7c0790bdd48ae91592b8a54b4a9425d52af81fa29ba956c47509394a962349378a53b1efc94f528f865e471a17bc16905ed1c4e1118712a517083c38284dd250b48ac9de415782ae1242940cb3505f62c3a933c6f10df60c4c344526588a24992184c3090d11499622289eaa4ab0d4415c82d0a47301ac21b514987923ee20bed14902f948ce08d8488a45f0a8c946522782a20b9238fc0830e621c7a90bc213239f0d1c8e7520fa35a0fc2040d2ad010148162ac921ea3c3011489e4d8980ba36249a051dd820e05aa8e0c64305f619da8dbd23902f546be089820c90e705f44398672a34705a417a5195889627ba8c9c0210129431650a8b6b88862daa818c3cd206138fe71f90bd079a431211fc55f047d443e089910e8f1b00f43c69316819300f43c680c883d7066491f925a83a30cbc16841cf839e07ac0e8518d808243828c3cb6b142a111c5bc517f8d1212ea503ca1713720bec5034b5d942e2d7417d8a88a2d3422c70683d920d9459643e84baa1cf02ac8735163809602528b0c069093944968b18088a233190c88c8cf4a24706c40d38362a22301cc24d83c2a21f0cc415b50ff8e5e020a87ac64302a2453a06fc01501bd439e0eb80d29aef01346bb4d59802e3562872c0351b9538b608582b49b1b0f4c1ec90ac9b1346540414d7b8d2e45826bbc1df029a009c06940cd8c8619da064c0cd000603226b8c3e700d64e9a592c447164935a68b188769ac71ebc4354d59803e02526aac06b078135469da8390819704a400780ca9a9303ec5e9486b90d619ca6a2c0b504d534e64e489e7069627d2622c0371889349629e934c9a4300f49bd4d178a6a4d8a3c7c37d0f1d0abe29482ae9a1f14cc9ad4775807a1dd25ffc09d17fd3416298938099fb01048914cf784264a7267ac215244d33be354926698f3158463c4c35842630d25f1c4d917c520f62a5883c979714d45e54ced844a4ec2674c03f22793386298934299bf14c49c84cdd84424a0262dc16518b530e632e8c3899af00dc9cd4cd182ba4ee2667c04526ed11c632a847099970d2c9524cc986ba4782663c379230d216e112885a99871c548c940a18142333a660c3cf07aa3eca54fc535153d098e2cd8262997f10140718436997b14d49b84cb78ac2158c38042e58c860b92658cc75257928f651e844d08862f3a51eca4f087e28f2651c51f0a2e1652640c20303fa078263acc751902110c2278bd4990331d451f844114ad31e62d185450a5931d6226844b087e2902638c06f0419316e12182f49897316c6388c4b079e3892638cc7118b70f5c62d4c7198963872631c0fb14dd316e1ed83d12155312e1ea83c91c5931169828080987b180c15b4c3988ee4a1261ac4d909f530b640d88009843174c2964c158802491427e81fb03fe134c37b8438981702b41374c058de21bdc36a4c01843a0dd25f1c1990426073235ac66b0d692f4e2f6829e97a313bc2788bb715b613745de4bcb879647025d4c0fd26c92cc615f82b4955303f407d8cf6947713cc27885fd08e5191e07e92d8837715d40aa84810376326c29b84771a6203f451d8c430c8e29ba31ec5ff0c7929be0209125047128ee0dd848114de34f40508103082634b451d824b183d28ee23b8d31073615d403c83f1147612fc69a4a9783be467a537c57502aa06ec2408c9b0a6e040c9a1884511131e042bb477585024e5a323c1c11a6906ee2ba81550c8e06ec08183cb0a6a010c07e83910fb61d543c08239025230dc0e08cac8c8f06ec23b864718951dce08a86bd901221aa323c57500be00ec08183cb0a6a0e443ed87810076191a0ddc103079614d423b81bb0ee6010c1c887db0f02191e11c8ca8837715d40aa86470376010c08183cb0a6a0e443e990fd0fb61e043aa87d10ffa0a1c2c086610d7a040c1e5853500860e443ed8781047232da3a7c54b22fe1b4c29185c68d7b104c07e81290472328c6568509097e4bac8bf46478376040c1e585350ee6010c07e83910fa21f6c3fe87550f0204a411c8cb70826328c656850902e60b0c648457b8e1a4a22284ccad0386) (ReplayFast.packedGroup 6 0x178c42e874901e6223413980bf04fa205467383f91a3e33ec197826d1ac135c66b88cae9b070e448c58c0c9ae3151465a4d3f89da139c22a8c5d8faa0e2a084c52f0a2213a427583c7021231741eb83d5079230ac6a7806b25de12546b785eb08be44143eb8d3f09d617ac274845f100e1d540b6818b18fe010c99d4d3f812a00c489e4c5d878e042469b83cf1a4e0f6c60e8c5d0a224bbc24a8d2f0a5e310464c803d08cd317628892ef092a34bc69984eb0bd613a422f88010fda144c27688031a7630b62098d2b0fca0fdc2d08cd8981b17ac27484eb08bd042660681091a4e0f4412b8c1c900713a427585eb08c230b422f446189d2139c6c14109981a32642978d3f1a5e042463684610082200a084cc0d1a7e34bc64c83c70a5e042460e803708cf4c240c2c5eb09d213ac6c541098bd6151469d8c990a32145c27484e509d635c403580491b1e310462e802f01ea042423388010fda334c695842f030931760358d7109ca038c62e50f9815e00ba6c7c5eb09d213ac11d87771b171ff422f4d3f8a8a303469d8c59193131760558185830a4e0262cc52f09d2139c23c8c6d008208e4699877f0d6e207c26f4c0d878e0f5c1e48d3f09d2139c62e8c11008a31646128479181a44bc3eb881d1b06309a62cc4e909d6316262ecc5d1b16327262cc5eb18b20e4a6c5c04509d2139c1c987d7103a352c6c1c6b709bd317628892ef092a317465380450a224bbc24a806b07261f6c3c08d83047631226c1c047094a025262ec06b0a5e13a427585eb08be44143eb913d225e00c40228c5d1aeb062c04a4d3f8a8a14bc28884e909d6354c65a8c2f25de011424a8d730bd644f462cd18b08bd30c66188c591a7d355e05480af0871334e27684e90b320fda65cc4ed09d64bca618cc31263632e2643c09f07f130c66698c87078e316469f804307ae0f541e48c311b16355c2b292ef092a35d423091050fae44f42a18cb89acf0a049c54c5999a6321c6c18c592896363c27684e9082211d46b38d750b320fdc87c84609b07334c64384e909ce11d46c18d7503821184a27cc2d09c151360e084e088c313a427580fd08c1512e27684e909ce105462c840f1b06359c0e0809f09c20fe48868818a88b030c8704cd399a65112a24c7d110ed511e27684e72891334e65c8cd3288e30c2669ccd307aa095c6c54cd3809232e494b87d10fba062ca2584eb012a092c669915107ca355aa25c4ed09d6015403583a71aad512694b87d508a950e627684e72871511e98d83d7288b120c69f45f78bee0a7aa21c59907f9510601980829507156c02d87d1150643cc92f543f88a211245b4543da63a09b421c43c180ea0f02a1dc6510d11437e86f8246a0630f6481852c7a04a40a41e98dea878315c41e0525d866a4972302c541258d180630286010e0150e694b87d508a543a687486c28fab1fe43ea45fb8bf617e4380543784220d3406181cca6031a8498054358a8a1652a19c64f0c9a14b2a18c5a9181550be38b8313285919de3208676a7174e4c88f938aa85b0d7460040898e2a0c4c54e4087811200040434145828a03440f3542b8b4e1032a14c56d0e01509e65b8594a18b4314a128a0b08822832a12c44f08922d8a862d0c516cd508e86890db097e4362a10c15d0325507e79d82751df904860208120a83b095c12a8192a8370e141c085250a2e171c20b541980de10d2489c913122a00baa0bc5ff05715056288851b0b8d504e13c8faca8230ef4037c3c300de10e2a07c211069a030c0f5540d8b4a171aa05c30f0e3150261af86dca7df18e436e41bb8376004a095c5430c8d0496095800502494f465f58bf909b62bd2839d3d120d60f2483953db8a864fba9e9c5b527b549f634f93d2a44f0bec91351a38d3a47a2238c65d2345058e0b18470a4d31a9493e435b86b649a23c5c3830f1545860359160a7ef0b3436982d0a5bf0a047b651358e1a13ea755c5b9226a0e2a740c03d25bd398e72d8eaa9cc33984140827b1ee1398674082751cc5396e72d8e60a07f3f7c81f8ece9cb70a0c13c827f1cb539869fb8e6104ea39fa9fbc28127ed175e2b085d6a80f3eb47548273203d50161368418a80715a42168d54a637150c98d53f3a7e609c413e8e80a8030704094800f01894ffe23a860aa7fb3e7c13a9012a7f740a413a8fb8a7f33e84750827320294fde13d82831edd4f969f2827b0502370a9fac4a307794c2e053930aa7e73dc413b8e62a2a701948a953f1813a07040624fe18a7e3f829f7c53b0a6a3f7a9f6c5370a7a150c85e4a8586be2a129f5cfbd0cd63e526fdc0fb01fa37ea9f4c5eb0c351fa63f483fa988b016c622530d9e720f5c6dd4df3a61a37ac1ea8df2a61b0f6c98653e7a7ce385c1ea8e10a7cf0f6c1eb9096a7cb366413a8d94a07f09cc81f53af9b4e4ebc6eb53e380b6453601b914d04714f86216915aa1333eec81582712131449643b803922494e1e1189386a5bf027413992dea7bf01046d953dd8a7a08e29edc53b22cd4d5601c9355153d4f666f382751b8d4f5680682751f294f4e1ac8340a55b4ab425d53d187aa0f3c83245d18f8a1e8c2e853cf9d520a047d64eab9d5640841398faea78f09742e853c58a6e1e3295dc54325754ef607d936ea61b0f5c81452cb82920b5242cc8590bc52a76317868895170c0c9738a9c82d3)))) (q (q (q (ReplayFast.packedGroup 6 0x10d407180e50786146c2b291d9172e09bc6178ce68fc313ac273899509da2f342748bdf132e1bdc610846d09991ad635086a50a59071e2a086bb27d105a6230840102d213ac27684e710fa2f320b4c49f02d2118420084ed09ce128c5eb416988c202fc0b48d79017e11a43f08d6e82d312840018461093e02fc273840109da2eac1c28407131e071c3718b69094a2a640b48b8705f6446451f446188c2127c35a47f589422eda3f1cd4f079234da3f0c0bf1862200c6068d87220a103c20987d71a6e3144374c53f19d11ad627484e708c2128432acbb709bf2fac2278a4e88c313a427584e710fa2f7a22ac3c707ba0f941f18c2b1a6e35bc01c853f1b050ffe96a8595073f159421d423787ae30aa0e3c5630caa14b20c2c0ef229902fe0e380bf1862061423a8d6b111a32aa0c2c0bf0bba30c427684e7046e0f6c0c24237986214cc05f85dd0d6e200c1cf8461103a207c42688650b72142c3098bb107ba012c035809508ea064468541c7873e30c405f81c70bba14cc69988030d6e34bc6128d2b046e0f6c6138c1c846f30c411b80be873f30c405f81c70bba13b4273839f07fe349c65c87e108a50ffe1cf80bf0bba30c427684e708ea31ec3fa8452873f30c405f81c7079e349c6a588031821071e29983d5073d02fe61881c7017e14cc69d83d507161f443ee87fd08aa303435a40bf838e02fc26f8413000630c43748d331a5613a427387e519b20ffc40387ee8dd3104c695853309da13a42cb85a907ee33643f79105181a34bc23c8c6d0dd2326226fc413186214cc27484e707aa0e2c3e887db0fae1f743fe8781103a115460687e31aba350c6ad84df0d5a50546168c23262232823f1c3d509da139c618853307161f5c40e87d1221a000c27483f707fe165c3f285c719c61ab426f40bf838e02fc20c4455879e32e205fcc310a66000c27484e70b4e02fc1ea838b0fa21f5c3ee881d197211543ff8d4a88ab30c41ea853307161f443fe8c0d0fa61fdc22a881b184e35aa22ac3d509ce30c4299838b0fae20742d3800309d21ffa05fcc31038e169c00184e909ce310469987e31a4e02fc60e84550fea1fec3fe881d181a13845d38d2e8fc713a427383cf19721f8c403c81d0ffd02fe6138d2f181a201c3c080bf1931309e03583e509d213ac2738495185a4efc28e840117be11cc256801901291ffe26f86ad0b8d071e3ff8415081e071a40dcc4d08aa309a0e3c1c71861115627684e708a9071e27484e7090611d440d8801181a31246b58d5b18ee071c0e087ef103a138240dc4ed09d21fb440d8c4707f20ffc04b926b1875206e40d87ed09d2139c0e38d5d289a31ca3ffcc3109d2139c3ff8c551afe120c23a8c831ae60704a278c0c88ab0f6c22a47ff986231fc3f791050ffd31fe6bf84111aca13b427483f70a16120c23a8c831ae62ea4403878110ba32d263dc7dd0ffa32e46068d4698bb16942d384cc98b3169c29647e18ff21f82617c25d164d11560778454900b20144324c2d87ca4bc21ffc4ed09d2029c2d083fe817f14cc05f4c258b32334c87b85b8982311d46a34bb188ea3092446cc0d100e1e04401885d090631ea42ec04110591ffe60684751ae5000e1cb800288bf0f94084c0491ae902fe01e8238800730c405f8d33000634dc2a28d3b100634bc64c854518b234ea001c0bf1862042469982371a763264289852f09da13a427584e710ba34bc2f5845f100e1ffc40087810fee1fb440d845509c2000ca228c2d18812176699888d02122ec465c885d1a4d2ec608482371a76104c62084e909ce1f8c40e84e1174f070423c8c6c911b10646958c990a2614bc23c8c6d0fca3364374c04109da13a405383f925ee1fca001c4ed09d2000c01e83f91882104c695423789da139c2ee818588a61fec40e8460817f30c4084852f017e08dc1c587d1030a1ba21cfcc5d073d1ba63e887d30fba1fdc65c839f0d6b35cc6a984950d6a0e9e20b8401074d0e7e27684e70bba114a11bc1090a5e13b4274838b0fa21f748868cb9046e0fe404b80a726360e7a35ac4e909d6139c374439f8a2609ac6464237821208dc98d8c9c846f14bc084839f0d6a217411b80451b06104c6244237846e329a35ad31b19410e7e2978109017a00fc6c183910fb61e041cf885d08310e7e653839f0d6a34641b58d0a90bb13a427584e7092a0e9c20086e9976212a45ef43a789da13ac2738ba709522f3211bcc0d220a1f5c1c541c789da13a464340bf9862042405f81c70a8a08dc2978877185e3044022838e846f1f5c40e823708c24c6c6554237a63635c20e3c1090a5e1ba427684e903e207b437184e7185635e443b8d3f0fa21f6c3eb87d301de44343c0881d0fee314423084df09c2114c6b88d870bc61aec42e88570ece1e4c20981c71ac2216c1fc80a7051102fe6188109017e16d412b855083ef1f441c540bf80f214bc37484ed09d207b40fb86e31ae201146c19447252e50e43e887db221a1d543c087dd18fe15146b983a7046e320c42d85e310ba1d24079888d017e09cc13e881507f233ac6918cff274a359211bc5190a2e13b42748049021a00bc04b83f91aca02bc05c8c55046e33aa1d3c4ed09d6015403583a71aa531fe6b892970fa21f6c3c08755221a01e467d8c7f0a5e01146c184791add33ee37484ed09d207b40fb86e310b6) (ReplayFast.packedGroup 6 0xae20d5c1ab08de133a198c33105712c8e28193a295d70d9c0a8876e947f1a7c8b94995834e468c8ac841303c9264613380b1268523ce18084708a9f14f42a7488d84a6092c23845f7820a17da3ffc53704691ca6082936e8e4f16242c7852c8e47477410646e39cde09c474546c3883250ac21046218506397a302c5430a6e41aa2dfc5351fc1153e01e82812751139628d85130b29123e15282ee88c739848158fbb04e63aca1d1c55b0afd0e862cd85be86ff0e2c8da8d0e800f001c65640638452027438d4061844e454a003c06300260e8c3718d35000e35344798c2919ae1dec42580610822357c66f84151b01001e031801300c21b8c69a84111abe0e8c20a8d81000e4e5a031c6e31a6a13bc27a837f1a9a018c61483ed19610dfe27984f507be08da031c0610dc634d42088d5f084a0f4427a848f00c21b8c69a84111abe10941e884ef09ea018c1ca8baa80c70f4403183a308a22f9c44640638dc6018c69a42c588922c8a030cc4f06fe34d40308d5f081e360411d877b10964f5c672859b0a7a0b1461483a30b76177412b801280c30dfc69a806100c715042408d8480c3313c04f82c518520dfc69a88f31a9a00f41d1822521c2018c36180611b09018e2418c7c80c318841d1803d21c21df4429877f0ea61ddc3fe9109013e0dec1128c0709de139427a854f0e4e2bac96c81290c361814032806300c2347410781b70e561db40fc88230f821ed489b82e726de33e466593c9230a35b46728463065e0e845c946c38efe23cc6a6837b0d86153c39380650ffe06ea1bfcc4f007a0e8c2a18728858b313c1628d850a820dfc6af93d719ca1b9e077878c86ff0b146c28541189e027c01e83a321c21dfc3a09142858b0dfc27984f500b60174162437f989e26446af93d719ca02743738d3508f635b41bf87229323313c1be809f0dce34d4391c7230a9e1b0a391c03d07460894391873d22851b9e01e83a30a861b9c43b87db0e86450a446c24d19990e8e1d186e31a691ffe1288ccc8dcf0f1c27984f507b20f3400982371a991b0e2438c7c874712041d18ce504ea09cc6c08c4f0d861b8e27984f526360f1c1e483d71a9a4efc61443a39b0a15049eb8d5f0dce1b8c02087ff189e0a0404f8d81074634d49038ce8874716a4020854f0c421504112930927ae357c1be87a90e3622341348ccd00ca016c1d1488d863e0cbc1508cf88fff3614371854f0dce188405687ff19f222343d482a1063e099a446c0410a824c223ffc0ad065e099a371cd850dce31f43ff86e3002616a49eb8a97083211f46b68c4f007a18c435688738a824d7c9f447ff98fa4f5c24184168dc731f49eb8d5f06fa18842a082250aea0a1c02f8c4f015a077c3718d810b3220c4931883b1a0a30a2371c4151a6a1b8c98d46e79a3a09f413f8c4f24de3602371c3d50d87105469a46318a8a171a2a7c0fd01f6153a310c5ed0bd6153e67c93c91ad913b6384928489cf17ac23244d589ba084c8be43bd8c62188429643a78426474a001c87d000508de2b283bc80070e9c27684e709d62f34250800283e706bc26a41ed808e43e2001c6c30a9e13ac27384ed074e2f34001860d0dce07b40f986e317560f0444684a509462a645eb87fb046e01e443982f905f611c45c347fb8aca1652361c4e7074e13b42758bcd094a139c1d384ed0d862eac2758bcd0006183437381ed03e61b8c54c899117ae120461c87ff0ff62e1a4c8c4e7074e13b427584a317991b0e27383a709da1b0a446c48100051fd635a84df09a51f8623484ce8a9f0e9c2a784ed09ce1b0e27584a11799195691f86c28a9f000c2a3854f0a220e9c27684e717561f846aa82368c772bd422789d888ab115421d43a7800622343fa83b50caa21f427384e9074e266c4ca899d080614b431d8b728feb13a4273887d074e000c4ca887d111a0e9c27484e70fea19544cd899d0006308421d8209080614b432c92908feb000c27484e70a9e151c3f087f48cab21f427384e9074e266c4ce888d0006264432a8461086a17f461049958c522dca4c8c0030a9e152c20b465589ce0e9c43e84e9111a0eb432a440b8d6a14b420584d2911b21f427584e709d22f7c1d3c003080211dc1d3484da56a010407d918090370c0438c48078802105a401c31d04420dd23ffc3d707a2349a11bc7ff046e34da3ffc3d507b630723fdc2fb10e51f8e2ea83b508751f863f183d5079e349a26fc3850a96316226ac1ab005d11b620384cc88cf0ebc2ea843a88c310d421b86fb08ab082424e43bb886a10dc37b9234874f133426786f7248105a60d891fe800721f40b484ed09d6139c0018461074e2f345ec846927390e9e22a8460800721f427484e7074e12840018bb709ce13a426f40bfa382445c9134003800605a443e83a7017e30c427684e708aa263c4c884a308d22f5c30884cf099a080c0d781ab0dea1ad424e83bb0aca00bc6b78caf0062119a22ac169074e115421c8435040a1254267445582d20e9c37b846909990e9e43e8169017e000c61884ed09d213ac273899717be2f344ca87e1074e1bdc610846d08aa13541028436874f13ac273887d0fc20f1c4ca84ed179a13a45ef899702d202fc0018c31087210d410283dd075e11541d3846d09a6169429647e189d6139c43e816909da2f345a784e917be02fc00187e10872)) (q (ReplayFast.packedGroup 6 0xa3c6ee8e211c3a387c6f58dcb1c52089c032855f048217ac2d0854127090a3e1c1828f1c6237646f1851f19390a3e060866107060e1c29f828f0c32141c2f58de11c56374403282410a3f4dd49b9428f90be219c879878126e2370464e8dcc82f30e0c1c08025003a05b468f40a3a7ca4eba03ec07d114601fc499407d80fa009400e816d012a028c03f802b083e149413788af02f2097444f4179849a0e041c19031258d028e03e823d02e205dc1c1838706b64de420f817912e222cc4c180d909d6028c0fc87a5005a0094015801d051e097448940a3833e065c4c2407d818201f403f898908a212ac4c3407d883e030417c835b197205d416b802b0a4a09bc45788b3114601f444f8529005a0adc1c1838704ba147c3c38eff205e028c16090351ee6406c1a488728f0f03043308c9d0f0e1eec17f451f87020e0c46c435b8056107c292826f004a00740b6809505f214a401683810a3e0e0c15c824706b6233445788b31146227c12e88ab11aa0b6446ccfeb079a3fb246ac3810706401c1e69004919b0be420f835b0182009428f8247005a14a415c801d02da025401588cd125224cca17807f11ca034c46a8904919b0be420f835b0182009428f8247005a14a415c802b0a4a09bc00e816d012a233403f897112a250bc47880d3122a09740618e7b05b239ca466c0c10e2e00ac292826f05f222ac466942d129e097448448cd8056007406988cd11de244446ac0c31b2e0b646cd48cd805a00940158381003a0e0c12e8913119a377c1e48ddc919b0e041c182d91bf20f246fb48ab9bca0b646ed435b804a00ac292826f003a05b404a896106b622ac49688cd11d6034c486825d01863662466c5170a4a31f44b7890d0b8e25ac12e85b71be9232e25780c0918712ac060441f85f2202406087171136107a45ec65305e922e638484fa916f03648fc9436914f1c2406c932891370d4c600480981821c5c01585250d3e0d541ba81fb04d60d023d7c039194d117637a86d881830304461845d135212a44d5844f1315117606088c308a226aa1adc96300fe22aa060c383070e030422e838506b61184658435b89420306060899908ba22dc1ad47578a6a2f2c2ac917488bb0304256849f0952328c4c1435b8182506c4cb84a511b60e0c1c3937912ce0bec0a88c73133a22f410a835b0eae33d4250898686b722f467c84e919b21ebc395845d05ca067c14b835b12f1030606084ad101222f425689a7089e12c44c348099012113467f4895863231f2404c0c10962072668588b28183506c63680c111aa202446d8c7311b2232c21588250ec2084c26c81990c720e041c38897112a48cc0e448958a52145c292851f119920260608d2288571c3461a40c198da506c6398381070e054c4538639018223dc107842b0eae122408d817b05f222e41af8719134211444ce442ba83631cc63680c111ee083c453815309d61ebc404842b12720da43958195032e25d4917928d12ca0a5c17d82e488574acca0d8c73018203541c18385085610dc4c6445d91f6336445e819919f21caa060c0c1114e31b4a0d815309d60d7ca05835f113614a428b802b0a4a147c47d8cd9117a24f40cc8cf90ee21e8c187919704d6246c0fd89a724fa45c412e8978818313dc4538c6d0916506c06083c7097503064ab811b018105e61b283691261030667482170e1a054c1bb8199186a136441388250eb2202c3b0817925364acc0e4805d08ba03bc0199441112a1cbc38d80c1113d255e31c8c58914f229c43e895698db506c636920d12ae229e453845112b531b61c083870c7231b2691c4a911ae328e0128381003a0e0c04a8ca31895233606188cc9a3f0254625489b841e085444d4caf86a632ba68ec36b1cc5107e28b801d005614941c083850b8e034c20f4c5987020e1c2444985930a31644784d19889a342e228898899ff112c4604cfb889e22f21abc357249533e606c893c99d70d2c8d54ce99136114447f4ce783f60d02672c33b067a07ec376837499c7114445948b788a222da66cc3691279334e0a18311059933367d1901704e63a8a65cc65305e132d68798c9c995f069419d4cad806e32ae29e934881db1c240764a8395062a7a653cd690109328625f92ec993b157c9d64c998dea1b5a646c34903e9321e2db92b8990707ec1ba4c7f8b6e4fe263ec21d06c2465a63dc9a709b2268263bc3130e3131ce1c28387273931b60a4848898d7080c0fe81e28dbf1b7c851901d04ea3eaa36fcc6b0dbe3f6a635c27104fe40ea62cc1a7249d31567928f29097e3c9a099c1a10266078a628c21d06ba078a3eac217226e4a5491341d183a20b5222bc7d508ad313e18391a6989b02dc20646518ada194497744cb89961222624c5a30b4a1c02623c15105f64a0a620d35125812c964f88b2516651926289931e82fb192c0a9817d0c9130e69f693db1f7614c47dc462b8c3e18ac2964c318e2a4e22617c38b0ab64ed2615c03f072130a60ef92ea984f14d42ad8d50984b010c8df4a9b888e2a6a611c15302fa4aca60ed16f0bc519768de812485ef197417b4c1187b231ac54f4c0d84425082603c571049244c41234be7817216cc1354bd78a3a14542ca4bb182a24cbc91341cd832e0d2c0e641eb89b607aa401c71710052eae9d89130974f099c071943c970f13cc9104b698c06) (ReplayFast.packedGroup 6 0x2274363c91908a2247a338c231045e07c48d4867112ee08c411781f123521af6456845112f519c6014801b01a612e447c889908a223f225cc231045a08bc1a38fe9200639fc06186c911520b6425c88a48c7f0e5440344fd8c7e137427e463f91ea135c47c44fd89b6266a19dc7070d7907c609d82310a32149c11786c909fa07c44b4833b195e257c2e3890b0b6e0d2412e9020867713f40f886c911d214640148527045e006c2e380d312160d3473141f183e208c419d833d859e1214166433b83e2256438c88a508a225520f8c4fd02760da418c830f063625642e68707114a285c46980d90c86085431f833b129a1a4c19e81f10dd6222c3d187b722e20c94913433d8276173406c82150676253491d8906867704ec1b48231045e01f419e833b0d8e254a31fc4fd0c7e239c1a689068c7f08c41178caf0c7d13f646386c912da26b427e867112b91b26118822d060a0bc417786ef0d8b07f41ba44fd91be085427e89b102760364364897f0d8a2492364c70b027617341b48231045e01f419e833b13461b1e345819509d243d2362c8df09fa26c417d82150e1604ec12e91710f420e144ae44fd89fa257235ecc1d24b519de11091968ce308c466944fd84620c4c27e463f920e25341a4895c8a5308c4116814f05c6242c292c30305dd13f631982ce88ff11fc45d44eb88a211244c7447f888a22d218ec1ff09f90bde10a870b21e906c62ad8537160d04ee48182f7125604ec46885250052149c116822f063a251c32182fb09d6249c187835f06ba06c44a4870508fe21b4338857504b220f44a0926318fd11fe275892706be252423f892f0d2614a429288630d8913ae17b892b0276234418e894705f614a449384b984621464293822f061e0b3c7c9900b0c7209d42e39062863b0bdc4958529046200a4116801b0e2e0c6c450831d1802238c06980c31cea3a5416c8e8e863b2284116894105ee24ac11885190052149c00d831d124e0d7ca1789490b8e238c06985b7018639dc16c8e90863b249c4a0831b0a3200a4293822f00360d7ca1789490b8e034c63f41b1827623441af835d129206c447142f7860a08c411682f7126e32e417882ef0c7e1bbc37d81fd04120dd418e894906be249a18ec9470a52149423f892f0d261c144a0831d0d7a240a18ec13b11a213ac23f892f06ca220443d880b106a4acc2e5839b087624d209dc231045a04ec627892a827714a4292847f125e19dc18e8927198604ec4a488e312061a4c0cb88a109721d9c44186c592821af638385b70d8112e60618cf7097224ea33bc927063204ec471847f125e330c4a48693128e250438585290a4a1464293822d1206171c2db86c110f61efc66586771ed20b647d046778a52251c18c89410e16149423f892f1986252434989030b6e1b0443d87bf110221bc28c85270b8e04ec32186770ce504ee118813b06ba0b3233bc90308fe24bc014822d0036238c665921505b209cc0698e768a53249c187834508fe24bc1188927059e0b3431c8949069614a2292c525068a183423f892f0462249c1698903068e14a60a488e28a4b249c29288e30c1a08c41ae814905a5149630682310a4a2524493835f061e0b3a292c47f125e149429488d1041e1af408d89030d8a33ac3b388830cee2502362c4dd095624ea35ec60d0d7a0c4c49346bd84620b4449345298a4a1ab430685288cef1c1c6434529863a200c23f81b506c608c40a182d08a4b18341188927036223440a1831105a106c629284dd03611496107894708fe24bc118830f05a2046c6758761104a44dc0d8447f846208bc493835106760cf40fd86ed08fd06c643e893a80fb06c403e451f8802490a10fc21f03c1145e36486e10d8d07be12e85cd03de178a20fc6f50dde0d44641833e870f0ab41a140cd8e1a03321c2c64302a21d643d8886f02f6489c339811b25310e0e1b09172870312548f24377867e0cec1adc5b10fc90c3633b86bd2565072633d86810e0105f62bf838b0a0a1cfa060cbc315ba136c5db407f8ab614dc2c040618abe018203ec231045e1aa41a1402d89ba1b12015c53f0721007606084ab003a00b401580c0803b00b400e80c1095e338a016c0c1095600742258cfa805712bc4c3402584a6312a00ec95b003a030418b807d07020e0c83988cb131100760608381070e1a0c24480c10956269c00e831700fa0e040a4906911fe31ec26e8c73135d007646580c1131200744b5807d094612ac2598999134e237410b802507ae05f2012c8cb0792262200ec0c1061a248c012802b0a4a09ac060871706b6194c03e802d0d12007417981fd06ea2374460883d011201fc257898881134f64706402d86b60e0c03e80c10702164c46e88c1131201fc70083c91c050076060802b0a4a09ac38b835b0ca60e0c1c39379070a23744cc8945118213ac0a98369042a00740b48809113626844d788ff09b6066445b401d803a030438b868900fa14a401685170056149415b897d285a0224161825d01a6171c72d9014804b03041ad8025003a12bc04a407d86b601f446e81c9089e225a1adc4b30181072603e88cb11ae03040e484b9130d0a3e2128fcc80fb232c03e41798e222a7203ec07d1166230c68c898680fb01f41c1838706b60b5c015841f0a4a09bc012801d02da0254060837707020e140bc8683049a))) (q (q (ReplayFast.packedGroup 6 0x169c3184321a886003c27342bd89e613d41f1823681ff00dc43940a18bd617b446f8ca880bf095400984fd014203fc08d804100be14a424493c925f208e46a08d3d19e61df435b85ed0e49017e05080ff0236004c02f84fd050e1054209848927924be46a08d2d06420af207fc01309fa017c05080ff014a0dac97c84831a290af61b58d1481ff029400982870df21bcc27784f5068a1b64260841508261ae435d92f91a5a0c8415e80ff16fa10fc5b64321868a1be41038cf3067e17b4a188cdb04e20c8436446b9a5f23502260c3450fe2120c2608d411b22478413f87db0f024db2260d2f91a7a09fc11a877d0ef6214c425861b0a161ae2050c05f002613f465d85291936239c05280a103be325c35d80a50982004c1ea818da7860e2a050c0130142017c29488e7014a089c27e828711da32ec47786f90de60d1436c818c898317942f584c1195106360268c9b06f232ec47a8ca9031a23dc64882bd156d23de2f58c970df213bc10384f1052e0cfc9f48ad710be0c844188c8f0b2e302a47acc970df213bc10384f127921304648833f0a462b5c6058321191d23be35d88ed86d6325a473cc9b0236122445f93c90fb632443aa881506d61422470c3951961017e02f8529872a13bc27a8cb080bf004c27e88e111ce310c02f81c10236122453793c90a51239e470801309fa4be2470ccbb193630dc02f811b10e2122446fd3c91921231e4ef89d709ae27623f8c6bb0fe122fe29a8043227922b660b8a9f19e522961ec92aa913b0f2c98d47a580262a0c0dd46c78a7e46e48f046c5a57a4842338c14918a1040e02d81028c97070c68d452981f633ca292c02916f913f62998537197511fe9e48cf287271c1c1a685b70059055e325815686530c0420f933105e61bb436243159da609cc82042e38b861714468413181c6039409841cb821630a203ec53f0d6e4f0c1c940299592136c5b9401b83e201f400d88c706be229200dc07d02760da40f88231005208b4117801b01b2072c483895d06aa0d84338894d11ce034c0cb821101860ca473d8c3b06d607e473e814f05b60bbc4a541cb83e20d7c03e81f10396084417141cb80fa07c40e5835112fd072e03e892503e2072c0cb82e386ba24020e5c13b04ba0364194800302760da4118822d03f2053c0e5852512d9072e116822f0396054416d82e311be0c547f34329827609740f883450f4a1f1c0fac2930dca48420e5c1f1068a04ec1b48231045a08bc1948fe50f8e07e40a882df11be0c54800407d80fa22fc44e85b70e0e04ec2e688a503e20d141a8835d115a13f40fa407d88fe07c41a2813b00fa0d741a98959120e253425c845112a630544aa407d88fe07c409d84fd00fa0d4418781cb0e0e247c47e897b0422030c94f923d0399072e09d81cb11ea3054363852911fa25ec4d280c3253e48f490b452983e20d1409d85cd0b6e11440fa8976839704ec06c81f1068a0da4274869111da247c470890f0b9a08440cc88ef22ae072c3ce872b0a5221fa0e5c1f1068a08c43af81ca91df07c41a282310f8e1efc3b381cb90f6072c8c4811b11dd23b609d88ed11ca06642db943712f64a743af48ed83e20d1409d88fd097223b247ac1f1068a04ec4cf8973122e17342db81f480fb1ab40f88959120e0d8c47387070b6e01f4472895289fb00a400d80d30d5a11fc28c852710fa13f420085c7083923c623483c291df183416848eb8d26065c91d48b58e12135c8c148b184f63f8a23fc8b108fe264c223887d134922c645f847f88fe23ac45a8441095222c2475c44f089212a44c045d1874243dc97644eb84ba174494f447f89d611fa474c0cf081210622c6c07318e1161e2c685870a59239626d940e91c71c5454248dd91a6078246dc21d0e2a0d844ca48d981ca00ba46bd24502810006000800b024d235607e84648b0b1a4426b8835104622e22c1c6fb0de21a2227fc58509fe160a3c4c569285118ae3c4823e803b00743154727803a1c9a1dec01d07791fd600e87f483db00740f6440b803a102a35ac01d0d6907ce00e81f291a7007491448d1803a50ca466c01d2401232e00e93869187007454548c1803a4d4a45dc01d252522ce00e9338915f007461048ab803a31e2096c01d025904c600e8130828300740a048a9803a48b2451c01d22d5228600e915c913f00748774899803a43b2017c01d005d14b600e852c912f1adc280488187aa30aa436c379185600fc8e5480984ea0a04739478f9cb209ec7ac47879fde09cc73b46e184261b82076c21301d91da603a8c068a571a7436a42af8a560aba1c3c1a9070d0cc608983308b7f150c2df4307860e3032247c161091d131e27484c68e7f00eca0046eb86961da2370c709235d0abe32b82ae8d9308a43c746bd841e44da34bc0e526f519c609d894d04ba241a25cc19f23dd0bde17c8c7c83e312e4118822f03e246a438a82f7115a25ec8e4845112ed0bde0f884b9199212e40f88715043a265463e813b06d222944ac895301b21734274819f0d2e0c6c18c8305142e234c17b894a870b0bec1c2882689731af447386710052006c38c86c901a612e41878906897312e409d46c98ce21c64118822f03e246a4187894c8973097425c46bda81619c63648671046208bc0f891a9027609744bb8231045e07c48d4813b04ba1af2338c6710d93) (ReplayFast.packedGroup 6 0x9461e3807d002614d489e8189023608fe02f8c9500fa004c29a913d0fa643f43ed8755050e16043358cbb08ee14220c4c05f192a0f1c3e990fd00fa004c29a8287014a1604335823e820709441ca8103193600e40c4410380fa09441ca83c70206029401b818904be016c9588c5284bf17cc0dd805d256235020c4c07d0026062412883c7050e1e9454f8c1125561f6c33582bc831309441ca83c700fa004c02f81891a05094603e8103014a004c02f848304a2340c1ec8189953e00e495587db04be0622128c07d02060294277820109e612ec0a18483090a094215ec4f904bf1ce4992425180fa004c50b866b1a824d5465d420180fa017c37986fd090a1a22081c07d00be1bcc37e811b04a20804081825f08ee1a22081c11b04a208049e4807d0026017c1e383950206340c67885352365040e1ca83c70236094410093c9006a01e403e801302061cd439c87510fb64c9c4564103806a0214191810284bf046c12f42018402082c03c805f032601f41038d0d0f4a1204698425182360804105807900be064c22c8251040d097e100820b00f2017c0c984ef09e612ea128c05f00fa06ec11e8258840f01f402f86f309de13cc37e8689254212ea03ec4ef09ea238403e4097a21a1ff43b5407d84ae01f424280971a8211e469885eb00be340c27784f1183e081c1288149193600dc2a080ff04721ab435d877d14ce345442982c10c3233cc17d872884a3025c60f807d090a350423c8d3104a203fc64d4251840e0af404b8c1f00ba01f42428d4108f234c42f584ef09e613c435d80291a2a077c64d8c43006e150411c877d10a6186433084bb078e0612103c097183e01f42428d4108f234c427784f1027a050c64d803710e600a601484dd09ae2b1a04bd2fb00fa025c11f80a10a7e13bc0c584f307de12ec33082bd0c3214fc43287d907920e2a04bd2fb00fa121465d92fb012e01f423c82bd0a7e097c11e8ca90142304c103805d007221dc99a91470fa21f6c3eb87a90e72214c99284c727d205b42fb86bb1922325c160825084bf4bec645853f25f6025c15e80a118260f3401c88772556451c3e882fb196909460e580ef186d08fe2428cba812f01f402f82bd012e30641e6931b1929025e242805f1a2611e468685eb09de13cc1f7818b097619843638c9480fb0af402f823f09124f2404b807d07de097c1288d1319e214fc1e482c884a3097c02193c904a213046808cd505b20efc89e8543197513069e4853f09824be464844c1a25e1f443d480fb0989097e02f93c904a231a46448c6518c214fc16c83bf23c2317a03ec0970416017c11f848927920af4279820109e2064c12f84c118d232246078c650a7e17b41e6913d00fa451c3e887db0fae32143d4873910a6186c35684c717a603d423985230c61131e17d932489834f2422c805f09de13c427a84c1180630646898cf1079a14fc89785ed10e203ec37c91b30fa21f6c3eb807d187e1ea44298d110826186c2638d07084a13745e744c1a79213bc27984f1098203d407d8473182e34042f283cd02ea14fc897865d0fae06d442992ff14cd13062af84c10e961f44093912f02ea30ca2afcc171a0205d49e644c18f521304262c5ed098a3522260cc33079a05d426044c58a7e44bc9e687d705f64b2204bc05f047e12249e482bd06f613c427a8d0318de3504679822b01f617b43a684c5183e01740ba916d024e0c7c3a587530e36219404b88911a7a50ac696809f014e310ca188cda898b03ec02f8d03057a0944662855f00ca0b645e987ab0f0a090211fc23f098a1d36637804119351316021804518bd097e12f80430072303a12fcc6f006a307a11fc74d19361d3463784771a6203f402f8d030d060af41bd84ef09e6089426284bb02da466c43082510e961d4466290f30efa019411f93dd256a1c6c12f8d3d012e49ac66d44c5878e0fbc60f817509891d3615e92fb0e991f3e43080f515520b0c15a474d8d0611dc27784f31952317c07e874d097605b409387510fae0f241c6474d80be32541e383ef071a304c3ed817526f91a16a0e84ba874309d41d0464b90c2049407e864a8a1332a499d8c5e857b0af464f82bd25f634a2262c8610e9a0c8a260d3cb0f9d0efe65a87d085d301240a6405f8492017a164c38b0fae214c3ed87550bda205430d81b50d5a1302103c2e918260f3464d405f89de13cc02f820705921a1426242c98592304c645820700be13bc27984810d0a12ec64d816d077e229400943bf9936322c60983bf193e0f3495543bf89e613d411b42c98592095400942c980be12041df931b09de081c279805f0d0a12ec0b68477059214dc3238d30877f0b2402f820709de13cc37e84f50d0a12ec0b6819126b2237c60f82bf0bfe0f4c69483bf0042334415a42c98aea055402f420784aa239c052836b0026081c1ca83c70fe24f24284420784aa0dac16488e70402081c0f180a500260f1c29b931b072a0f1c27a8d1503862b145658a6f04a61124005914d183d23be1e3931a91cf121402f42c984aa004c02f82c9057e029423b88e68a13326c64885090a6a0e2c021917a91db010c32e48e7872a1fc4554853725f229bc0e18d1491bf326c67e8cf28fe30e541e38c5f193632a428480fd0df3010c094917907191b262c5852c898313bc27880c117a2136426b8ae0887f)) (q (ReplayFast.packedGroup 6 0x25b6140906c92d739b413d8f7892d33b0c7e98273206d259e4b3828304ee40524b3d06304f6402a4b2d3f912ca09ec96f49659cbe09d473e415f82be197a3c1c7831939258e30382ce92c30fa420c495f842a2762334c4f50cd125762d3843892b7196c179492789e2249a4acc5451291255e386870517f11a9e29f854327a63f8a351c3430d461a9a4aac545286a505436886cd09f104ae0ba812a8e3b1c7426e84d715e5254e09b802e922324442944951a616419a4a7c8a91ab12536335902892971b4c2a589498ad6171a19ac5b10669251e9728488928b33048a48fc4892f125c25d49418cd63df249ec54b0c92171a49dc5c50b86196a28cc5270a32171a19ac335238d24e62028438926f030c56549358dde17ca184c717061124ce1ca83f09263001c1e1492f8cb60af2496c4dd238524ae2d286a30a5919665c386590a5924a654382fb16b5125e24b8488924f13cc2444925803a160a353c6a70a59248e2bd8b74923f3ad43358eb0923719ac85b465b8cb6195c296491983e6134a48bc26f0a460ae22d7c5af057924562d4852c9227156412f4333866602d4331491186660832487c6cd0da20af2486c66b2135242e71f8d8d1c4e0f2c717490987ea20fa483c8d10d1124160c081870419240e4ed8a2914ae1b8452f49019dfa05d480648ff815a0ddc13348fd8156034a47dc4c505da15ac296487782ea299a22bc53b08ae21da47cc20503fe078a47bc6f50dda1a2247ac8f51b960f6c7dc48f587aa0f5c6ea45b389424942105c7dd221a082c418440d815a16cc13692a70819239e1e98d8891bf05ac10648bb91a20dfa456d30f115522a60c1818f04192296736866b1ce1228e469820c9123042c017465583321a4432a487180ce48e2419c8331cde14c473648338a6e14f47674815902a20ca432c0cb0efd13460f984d090c3008423948418d6a1332065c03b0ea61d04065481595ca205458c483393d627ba40ac44716391fc62a085768e5b120c23a8f1683971cb40e58a908f9f08ec3d5d14b112d1e9629e85411ead1e2e2d4928e8f1300f49c947858bd64b12391c7230f0a3adc13990328f0b09d41408e828ed716bc2064751a4c610723a6c6b509a51d2e07e81c10076025c3a581288a1f44cc8ec93c0864314e42cc837d097e17ac419850f0fda441419047359cbe3e740e08eda8e53102426747239cca3f1c13d8f728e033ddc735827b1fb51bf613a8f96835b137426b8ada835306b40d4802e8de7141c307857c8d8f07fc90146b981de386a194c2a306a20ca2236c46908d91a7e23492a68ceb0f741c0406d80e201b4106465d888a270a322c05d07a61912325c53321e119160ba80350109184e0e9820c8c072e0c17d8a928c031a7c1aa86d88bf702d410643098ca60c2226ac693069613522f9c3031175163629e8234800f001c2c645bd800e1e220e4c007039116060038c408ad7001c624455f800e1c8a2aec0070b7914a600389908a13001c5b444fd800e30f227cc007284d13d6003935089e7001c30044f1800e17ea277c00721bd131e0038cb6898b001c30144c1800e1e2a088c0070221124600388a888ff001c8aa445b800e44a21dfc0070ad50dfe00388a28593001c88e4107800e041a15ec0070e010836003820c850f065c3498654818f003c00280c684bf14cc2ae861884a300f401d8eda836f00d407793f081f303e40db8128847f14141fd420b8a16141c1fd80090751081e2ee913a8403142c1fd41cb85f632720ddc45b0c8a12420aac3d72635040e3bc90fd2681029601b921e814303f468b407d806e4d7202fc02704dd004e0248093156d001e00380a5090a0294100807d014205b400984ef09e613f4241847909760f1c02f8103193632a465d85eb06fd040e02f80a102da13bc052820109e612ec1e38479090601f400984fd050e4be46a08d310cd617ac081405f814a120c03e801309fa017c64a92f91a05040e2c0807d002613f442188410fb2214c1c58d0f1a810296050816d014a081c9e4807d0dfa017c37986890206004c16884fd142e19ac65d84750d710296050807d014a040c0ba8013050e12040aa82fb037619d40e58c9b1a5201041e7921e839701f40098535117e4be43e992d1193d06ee03e8013183e4d6460941558902040c03e801303760284052817502aa326c60f85370aee19d43bb8cb51a510556081807d002606ec05080a502ea14d445f92f90fa2304c8798675193a327a081c07d0026017c0818d030a6a4be464a4103814205b403e805f0de613bc27986fd0205028603e81cb02aa017c37e820b00fa072c0dd823d05ea004c05085370aee4b643bf80f50ea628ec554864b0bfe1f3a0e5c07d0026028429b85290396046c67e848925f211fa0e5c07d014a01f400980a1039614a437e805f0de61a2429b84ef09e24be46a0866b142e050c0a48a6d154e136455641cb8a5201f400980a10a6e017c6818d13008a47843ed8781260d062616081ca82070e54240917e814302842948c9a8143040c03e80130a6a08fc0218c1304a206245718c9f07960e2c8da80a0831301f40098535078e0622128c07d02a906260c4838a847f01f40098535020644f43eb885304a2304c5718c9f07960284242823e8143017c64a807d00261bcc27786fd09e21a2465d866b01422eec5e084d70c25) (ReplayFast.packedGroup 6 0x2d9a506ca0d284a2daa678c8d915b322bc21c4a0d941a110450a477393a22b7c2248ad8892719040a98773092533ae29b81c1255d04c6098843a99d3076c0ea847e99cf249c2394b8387aa2e0a643c019232516fe64385bf1f7a14cc7dc4ce3a12a4bec7d5446f88de2a1266dc9cd1936149266cc8d90875335666a8a15089a2de266ac44f0896284a49cc02f11b224e2669c56925dd331646c81ed086d32a665483d507ae390262cc1d918b127365098a19139a1b845044cc18052286265dd2bb1fb932e636586cf09f12e56228844717293126534845114d52b2656489cd08a22b2a5f0cc4917f5251e4a391d917c132de71192bb1ba532d622e85ae98df00e40218daa8d77071435d8c6e995f3eb495d9096995338a41ed90be994f137426d8ca397d62f3c2248a4e956712ec23c83b709392a661d8802e8cbb197454c8449155529b655984dd14d9327e2e688389937114438e49d789ae275a64bc4512731325621683f097fb255c384870f17f9236607188d8992311ac3054c8f935a14225f0cbe105a51176377845c991711144e94a0b941611445b24c8991421b62303c60724fd321e2df85410a6e42fa642cfb12576426a641c419085a1b0a63fcaa713b211245734c7b8dea1bec32c4b91868e0d345c8405f8b620ce402f85088cdf1c343374c798cb647c22fdc1310d8d163605885fa8a0314048a5858c87eb0fd43bd49a598f226946e54c7987920f5c6e64c73830231c627a923682d32f9c0b44c6f9ce24aec75a4c6d8872305c07283c298cb2f9c20c4983956a0d2c58949639316260a0b3c16718c922e61e48e308433086445c47ab92c61eaa53dc59b195529d6251892724a1298e53b8a7b14c615ec53a4c698c86204a632c0e526fd18ae3158a6498c3118c1eb80a298bf4ff48454c59826a074c003802e98a708444e14c4f8432084c4d94ba5868e2e9256ac34d06922b52626cf3b02ea389a624c4db17d9310e0d6931b1b9205d476e4c419a9217dc78b4c3fa7aa41b24c9cf971eda3d744bf8f9892df41a498d8f9c8c4318844b78992987b3e4c98d905e86b30d6416a4c3b8c4a18d429647ab859e4cac16a42378a7a1eac870406f80de08da61bd05f25763e4a4bec02112f930ce2cd89ea866b0dbc19a82bc926315944984c29921e465a60ccf751cd209ec7ea4b698b9e2a2a27fc5dd09fd2616057876a92fb007c0d9806c85e3196c17848b19ce222c47be49718b521c5c1ba8b6919ce14224b7c27904fe3db24b3c967130a3a82310c97d1f41185e30b8c1912e23e8230ec9ad0571185e60c896f0c41140e30e85030c2d254e2db870711c921660a58952905316dc10b870d09ba1af41a6928b133a20a433586e510b1309e26d8a4e9843030c5f14c1f9c121adc7064c1d8e2e300260cce951f260a048314c17915e10d257dcaf713ba114457d4c1384fa3b3a608d3cf21492b1e2918ac6981f42dc9b58fd897bb2f741e140cb8382032a606c34913392ef65de8bd9981a296c2248bd8981b11142288a4498172ae40cb8b148dc7396c3714c07980e4aec84890931ff225fc80c4c079f4e3dbc7d28f5f15223ea2601c5dd1f712f7635585bc97a70ebc201852c953719742288a9a97a307740eb820c979726b492b4bc18a2246ea5deca5f17f2111c5ee49ad821e26b25ddc417087631325d8c54b0ad61b2c2e34b938e221a224d3cae5252d16be38a89a68b5716ac2d7410d821a182a5c3d187287e28342228a1297070f247a0407f80fe14dc9ca437f86fe243c0f8410d821a0ba232ec9c50cba26fa5b4c6530ad5241e3888906922f1c4436c4337866e245a5adc62f0db92cc637d86f70c1622ba572d14114c92b8e4f28451161d2b6e5f3841a958f14542e34ac588a211245c94ab78c522aa626f84189207276c481834b14512a9e57489db088e2bd254ec8af08751c7627b871c8de714cc37942078a62081a548c3c912fd03e601d80f8874314f41d049578e16255a545c213227111b6352846c8e5317fc59841af835e1ca2300c7150c012a16048808d1507006c01748b7842222da51dc367176100b6384802c93d70a0497149b197ce105a4d7cfb51ec23ecc4bf8f708f5b2e743d685f692b70bcc973889e845b256c11682ee919b4b9c466489d9f3a41a4838889d210926b6089820c867f17fc19f4947928e0b4a32cc659057926ae20884888dc30d2c37049a983d62caa37fc6ff05610d6616883590571269e34e82bc825f04fc097802e934b0f447d949a38b7a24c20d6ce1120be05d479040c1818206b457084d9177926860f984ce91bf009c05b88de933f4f9c47a82711be52676384918291bf11fc46f499b89ba13b24ccd00d1d2e09cc7ca4989931209fc4c48275203d265e37b86da9307260c6eb4081806e02024cac2751b5926464c883db07ae41aa4c1c9831be9264e8058f9304ea418a3c3c7871ed1115e1eb8456932338041ea8e0a931f0114613498d84ea0a04744498b9316370c13c8dc8931709d413f8de89313504c7bc498789020fc231ec2c30c791b8e73186e304ee09f47bd49859cfa09e474a498384e238624bfc5a112fd260629d86b71d5525fe0538425267a2a824bed01504e2418a4bdc2751b9525e61e4846292ef16c48e34975894a4bba030c37b00c125ce6ce8dc7050238324b8c27d1d4125be13f82811d29))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34de20992d7087134d68088f9d04ea421a67fc1f119fd34ce1418dc89a6350848ce84ee9a5f028c23183d912d534b60f888a1122d34ae59985791669127663d849c9a5318b436e4d279a4e37f41ea8df69a4f0f6c1eb904a9723389c13a8dea964342f41ed8e2695c3189454e4acf9a2205ba4c1c98317222b841a48ace9307260c5904d159a2a25aa68fd1c70a36444268bc0a308c60f343914d15879e0f5475790ad04f64092680c53f27852ec637a86ed176133ce25293be99cf479412c498d850639b24b5d03f12d6263481f4337935a0cda286cbe90a1a2f7a2f7c759101647b42f792b28233082408c88d898a7083c6294ba597ce1b8a57fc2751d192b5656a8ba515fd339613a901899772ae459b834b16292ed612984af003632ec187893d0d961b3c31285c318762ed42de83f099b714d41c54cbb863232ea662cbfb17d24acc5574c7f803600bc63f80d299770dac0144cb59f963d947bb8a911f8532be0d081e2994f02a40734c8ba7e63e92606c693181926761a6899c821b0de41bd90a88027024c009810c877f0efc1234ac5958a2e7a35fc7050d7d32167958edd1df636c472485370dcd31fe4698118986f0f7461b4337816a0cda61ec0cf24ed2ff627b8bfc98630d5461845ad8b5a46c2448c2311121245611789148b0b49bc4d8417d8a6a05f2274c4e90b0922de1b488b6986f15949fa465589b6195247dc23111f51d5e1bd87568feb152c3fa4c09896200a2486c90d1d59301e60b84370556236202fd34500bd2fd61a683b297c3484c300816e976b15143644303860624e2592c8530a052a9e80c82731d49198e8ec869d2492198a486d02304e63ec222ec92b24fd00a6254802886070ec466c42c5964a499416289ee849f313c89a41e588320f7421a4029872a006c01481e508ba2b1c18782d5059e042c1e3824f0826037c8cf804d246e11e447e81af060624342a28cf1176a2ef465383b2921b006c5da86bb121a2a9c1a68347177a2b5c90c8938921b30f4486931b1a012ed600d8ce3154e0d341a38bbd12721bdc1a08ba3174211445154aa780360ecc49c86f7068225041a489cd93be2be42288afc9283273c569845115a11aee4e68afa860700a418782d503ca093c23c9237035e013447e919f0826006c22e8ac7059e042c1e383030a8a0f8c126863119e2486c6898c07177a2c941a58c3686070c3c16a804d01be0b3c08583c70036344c9368303154e1aec1948cf907ca33145da8bbc8d77344c35d8c09166d1aee1a592871629093e01481e508ba0c3c5fa86bb08322f9c16a83c70036093c5de83b314860d344a08c3c88bb0c3c16a82cf0216170c2e2830f232e07f438a860125ae11745f046bb80520c3c16a82cf021607941e38bf51a2649b420c8c7f04b22a142028bbd06061aec553c96f154e303a63fc01b04960fc4250824f235930de56289e697eb18c42d3896097c3230c2844aa78cd632ec85d494799e61182460d2d725d10ece5538c7f08a20eca2d7cd19038a070c72343b3954e322c63f4303986e32bc3358c84849f04dc0a58395080a236442c8a850762230467c41e5805212849d38413072a052416a8303128d00a6254839500520f1c00d8be10b8a07945fa92d708ba48dc38a86010b5e1b6433188a10b160ecc2c586c3075e0fc4127857287670ecc685896f187a071456443b3942e250468d41e597c200a400d81e5009a033c63e825504a6316449941e5803600a45f085c508ba4b5c38a821d18fa1b640f28255049222842b983b3028d2f860148be117ea48dc5f08cb49813325c59d4bf5802e30225f0c02917c22fd4067804d003604d462c8a851a2907960d181e499834d1415e4147828e04d40174bf580522fd4660859d25d533065fa8cb588322e1c5648d1b0802310c671834d1a3d310e2928c9b19812fd60148be1009a074c20980cf03b22b1c00d8135150a00bc6218bf519f215146788b86988716a4036863104b12fd644f824318b60bbc37a938e97c300a420c85a70c62006c0a38135170e49cc0178a85272127365f084dd09b22fd2014c3950052006c2e287150db2228422e92d7139a162c1248573075e2e1a014c9cd09424a84563837119ce2e1c5648d1b1a3e0d34671802909ba10048ec8b79167e284c4758b5e939b12849508d27078e2e1c5648d1b13722734209859d196a2b1c68f8473069a0eec61e83e51885273668d8b872542349c2da801b08322f9c20093c119ca27342e292d70e2a465c49381ff1a2d273656489cd1a3e336c061834d1d4d349e63e821d158e339e0f181a1034e11ca65ad2d7196a1c546734d238b5246c24dcca89137211445434d1f970228642288b7c9a372c2c4f1845116113466787906103823a5268bcbd30875181e0858e2d0c0e0ac268ac25507e1344e55c8abb08a227224a0c94126364fcc486c90d212d2506452894104ee34066808fb0928325047bc4d118b524664909405f80be0af2686c3190ced313e10b8c4e9a173a5c98d8e5e9a0f3fd4806906712fe4192681c24b049a483a325c66b0c9531ee3778c7a8cb7196c29688af0b1609141d785729a0319ac7d64cff92560d0267ec65b118533ee126847099f30fc49818258863b10d421b86f1063933de1d785d508691ae635c8eac99eb10e421b85d5078533ce304811719e12dae66a8a0b9416) (ReplayFast.packedGroup 6 0x82405480e5028e31c22d6c6870b12322414f45779662355a2b4ca0716ba285c228892888171144503432d848a31e2193c04326cd0c962a58cb8853f1514a0a829f0b290c7e37886fb12b10a8621a85ad086d0a7e343867d12b10a7625f87ac853714fc30d4299807a09cc98b42918bba3e7a03fc03d00fd081e12e820683df000c0f7422b8426266a0f7c5b70e1617341a486930456199c0f7425b8b9a16dc646422b8d261c2c95f885510f6178c33586c0840f1a4c38484d721d247d2082c10526c505c626e899c827744bc098cb250fad049e3b491e482031e04988405790ba05d402b40a58a8e4cda043c1bf1391021624a92ce80af442c043400da6221ddc3ee877f0e6e14dc01b877921fa4c4c3be87bb0f520f6c2ba800300f2003c1038121024e00342a985070aaa155c02b8083010a03bc07880eb00fa092462b8eb91d464c0c0b882d705fe0a7414f866d063e0404909914f064e3a3202bc00b00aa0a7c15082d7063e091c9098ff104e639e2006c3db040e048409393110eee1f743bf87370a6e00dc3bc90fd26261f643d480030b6a003c052857f026217842ed829102764534043800d0016015c02c825b06ca0c7c909822b053e17942f885f5106e222c40587c925660a641398c2b206a3fc48fa832d205a15c43b48b4d032a153420591ac85331e6c1b28e79051209241928ccd02ee1dba115c36504560a64173864310621edc34a888a84b70a6c150836705ce190c2fa9252840f0d1413e82711d1a484c9358d11016a15a498d8d4082630f6c090812702620f6c29b8037001e4c4405287770efe1de43ee87370fb243f4989857f0bb60a44103825d1d1a40d47f88c2b0ed2096c8164291a6221ddc3ee877f0e6e14dc01b877921fa4c4c1ed857500f203bc03e8eb926361da475a825b87ba4792103d3110efe1cdc3bb87a90a6e4534043800b00ae0a6c14a87b305cd04c61ed81210a6e003c12d9213063e4c4405287770efe1de43d4873721fa15fc2ed82910f421e7c3d88793051203bca20808700160b9c14d4127921a2b3c2a6931b213504861ed853700f2048435c93e2824308f42ba807900fb0dac12c400f801e416c03e8dff18e63e44007905b0c8a3fcc03e8dff07b6016c29b93210ab64c441d280a50eee1de487990fd24be15fc91386430bc2358a03ec01b1f22003c82d853700fa0f541e7904f20a2012c03583e102da062c0c781831e1a049c74984f5005e03d409081b524c5049e007905b00fa0f54827804b079e41441f08f9103163c3429b8577026241743bd884b0efe1d4c020816d00d6006c2a7820720a6402405c802f01ea049a098c00f20b601f41ea904f00960f3c82883e103163c3420a8e9308ea103c82c90570e96414a03ecf9100fa011401e904f1d2604c420a905c82633e4403e803d1d26011482780310c8a3fcc007905b0ab614dc2ee857f10761f7409883e120a22a84208905287c301ac1f08094826301f47c8804103163c3203ec6451fe6003c82d855b1f2214dc03e905d0bba2c1a03ec07d1d263e4420a931b209d01f67c8800f20b619147f9855b0a6e2c1c007905b0bba4174007905b1f2214dc416877f0fb230ac827847520b2103c241905720a61d2c786400f84ae37fc7c8800f02aa413a007c483001d012600d80490262321c66c400f9e1a01f46ba82571bfe222482783df0c8a3fcc02d8f9120a615943978e93082a417429e8599195605d42bb932125b202043bb8443001e4cfa397c5491f2203bc397828104e609f482e9009208e08bc0b7891512aa228417193fe9aeb35d412b8dfe9aeb3c347c88889209e10442078e9320ba4164077853d05024d6a444c6451fe6016c7c88f0d0a860f5c9908caa8e5f1e243a0877f25690f261e8932080fb41447c88f0d0c8a3fcc1e4904f04aa095c8228dff02ea0f4403e83a50e5e14f43ee905d1542103c82943c99f223c34020854307920e4444487da9957095482243cd80ba0f34a204c739aea3c321e9c5dd1955061e0c38c72820714dc66b83d302052e4e3298b928c8b0924822824d20b63e441258dff1aea3c3442e81750efe1df439b87bb0c8a414498182d705f935d67c893550906413a6b9c23b13d61de4282932c816f02dc4a74d4184e209f413f902d1d6a49bc86046598cb2350264cc6ef19311bf680786fd20e935c67f582751ffd35be36a8d6f0d361a643934d6f91ee1b526b6c03d25ea0e726b5c449163d18562a08615047135a64c180c119c535961a881b29ac30b441b14d13a35a096255dc273202524064808dea939327246894ab587e647ca4e4c4a9156a27242278aba9abf120c20c496d9f2a25b474b4d5d86ba0b52660d25d1981356e7228e5504ea390a4bcc9790e4535569408a76932f1bc44cb4d53a59e339a362c36501b21b126a8c545117650d2239c4f30cb211ca039c49b00e5353e58f8d4d93d2114458e4d4b889a34e2073c06701cd046610281189573126c25d49a9966e26a455c4d498b6209aa6a3d0e3231e14a267fc4150db91a8ea0a816f19fd0a3e1478fc48ad350542a6851902de1a8a0b5c56927c101ce039816a9a873f147b38f7912fe3f323a6d1cd282a1d32287c489092a143a430c861078909062ad82409a8316f41e14d3f8b9a35ea484c5310bba24246704d3da4aa0b52353c6a722cd34ee31785c51a59)) (q (ReplayFast.packedGroup 6 0x4e04931812d024223e211fc275202d082e13a8f028243175421c80e324c6082c2ea8435076a0ee467b85210a220dbc44d812117b9082e63e87508397175421a843903fe15b428d85111852171a097c2d5025e49620c3c04b095a0252090c4012416105c20e86a1009e06ac67841038a96171a042cf9f079e3e5a011c3e519e50036776800d047e3cf2006c00d07d2003412b8dbf0046104472b80ef1ea2103c7ab8121030e3d0c61b842d0aba101477687a505021e340648f07038a49747974023801a04840c38f43186e108c12b8dbf1e8e008c72b803301de3bb40e58f07020608bc2a48565186e19f4343856b0b8e0dfc0428d2c83974c2c88f8298810b10cc3c58bdb1662007c042402382423d1c0068549030e3d0c61b84230aca10547ab8f5108ea128c7a592cf00de12fc5178023115e1fcc3f785e50f02441423280051dda4f747ab4187801a095c6df805d07a2072c7a38371084a395c20a8f571ea211d47a58a2f0fd61f7c55081868397003412b8dbf0822395c077840f1eae0f4402e837a8243082c78f8121001a095c6df85490b2a4b542b285671e863bdc02e83d1063e3d5c0e584111cae03bc1bdd4410e621de411d8eec83973d0c7a38435154210943f381cb175d0c7e00682571b7e15242ca85651e860f4402e8415081e395c1b88f46841709540064121801a095400682570d8e152425684b307fe32c2081cd671ead040625f85d0801b00340908dbe801b0c7c7ab800d081e3d1a006cf551dda003466b877f0e820404081820b1cad00367aa8eed063e3d5c0818e5704e609f47838f2f0b524a3c0064371813e00cc077810521fd0c7e7aa85310206395c01983db01de17744738f4307ba0c7c77641d187b6073a081cf55020617741bd41039eaa040c1b88eed082a3d5c13a83db1e0e4b740e8931116ce1de41ee90fd19c23d0a1b8c24906e1040e7aa810307b62c7a081c10307ba3d0a081cf5502063bb21bdc4151ead0dc60808eec863f17741408b1e847f4c6c1eb83d51b7e095c7aa420b84961e240778dbe839f14dc2ee90fb13d5048612b8f551dda14dc11281211e860dec2ac83cf039e395c20a84111eae3d1c2cc8ce1084a082c41d41cf84ae3d547a183cf1dda1dd47ab8f51081e3d1c04f842508ea3d2c25f83f90fd61f7c532824b1ded04860e78e5700960f84035801b024208fc45481a9063e129467a8cf2863f3bb412b8f55081e09b47ab8f070bba30ca11fce5700960f8400d81211dda08fc217840f277e3d5c2538281102908fe7a88eed1cae00f4035804b0242095c7aa8f47083a129423a93bf19a63d2c49c80e301ea49ac04b8f070eee09cc9cd41cf80960f84035801b02423bb412b8f55082a10447ab8f47031e060c27a80d311a612b445481e3039e3c1c13a8cdf102a211c211910d2615073e03591b125ba146c1978c2d18fd062625283c2824304841f58f3c82430f1c98d8eec82030f6c77b805b0202395c07792cd04fa0482080cef70ab606247ab8d05020221120c4d355082a3cf20c3c24d1ded059e17d8c68829b1a4445a4105a21a1f7402e8425047e0ea2036c01b08f212140369237030e120c0578417020a059c43e814d02ef128465841678b8a02a469b81890aed05360368483246e02bc20b810502ce01342ce8187029a121425d835f0051041643e816700da120c91b80af082e16d4026859d030e11e40d780a901be23f4242801b017a046c0bb831f053e0c0c1e384a100520fbc1a28189058a0ecc5de858f0bea073c1b6810505ae157a0bbc04d00da16740c3923701be170447e848302ee12846ac8371068a006c65889390dee0d044c1899f1a9632ea1b8c06d246e061c0bb84a11ab2120c0578167009a16740a68479035e02a406f85c111fa121400d8cb108c224e455c86f7041a0dc41e2818927ce0d046b443c586da0b3a0bbc16700da120c91b80af082e16d4026859d030e11e40d785c111fa121400d80bd023612ec5da8029068a06241e28303197e172437b839b07ca0d0c0bb864514ce1aec4ab85170c0e199e64d86670be2325a333c9d713bd181e32286670c0e25044ec8af109722afa333cad717de296c25c8b548c0f136c2f88b5111d62e6228bc9c9157a083c4d44177878e25bc2fa8cf905ae181c28b926d196e298c607895702ee19ac27689a88c0f27340e787630ec2202c4128cc5189e2ff427d4517820a073c57d894112ae323455f8ac108a2272a082c7650ece1e5c441828b0a2e4c6c711810520910f1691b80af082e00a41a283c7176a50542da80df017a046c1e28a43058a0ecc5de858f113a073c3b287670f2e220c14585172636246a2c7c64509ba199c2f8416780da48dc05780a901be12bc25584a301cb33d4658406d90fa006c067804d18b2077c09e848500da104c0b28cb101ca10da0b2c4af005101b643e81d903a6006c067804d18b2077c912849102921214241847902ce0fc45c381d903a6006c067814700da12440a481df009a1a5c181816525b6181c2c88b3082cf120c20b887d03b2006c0678147009a31640ef92250292121423c8167196233640728be70dee116c93f81650dfe2cc42c7855082cf21f40ec81d30036033c0a3806d03be4894248813d0976059c658466788922b9c4a98bce8c8b1c749e845f59fa24bec85945f189ba309a072c01b03fe) (ReplayFast.packedGroup 6 0xd542ff82c3057e167415b42bf86c217fc10e871506ea1cbc15f9225056d17e636986a3082a17e45da8c7c8bf31b2c36785f9057a152c36981f1241a32c431288ae8bf317e436986a3890a079a2fcc4850df61b4c47c81f10bf2104c3658721087a483431c8b868adf15bc63588f90d45000e001889a8f5b000c3d646c580061b12484c003229d22de00188b691db000c8db48bb800628ea455c00315d5229e00192be8edb000c3b6477180061dc20fcc00303f11cae001872a8edf000c3b7488b8006222a443c003110d20e60018838906b000c41a421b8436078464082050d464672451c7111add22064408d4f089a113c599489780d24962447c5c30aca3542432c8f7122d210e48f931b11491ec62ac8f628eb326d410b8759104e44d43d889f51086272426c89ed0d3a238c4f1484389ee006c63e8361043a489412a8253058a22041ca8bb507e249cc93d8a988f6344d454584d7139227b40d3867113c51d66001864305f6054438682170eb21ec4437817b244e19cc4f1811b052e1834169835f06ba0d444fa89c913ce27c44f08a8b0d2620ac44d483d8a8e13c4296464782ea191a40cc3d90a6a05d40e188ec859322ac2a39435059214b2054c0a90156253a390c54b0d9e170c2de852c8a4f20f4293801d09c90b262d282c883b301a403381d889c307044328cec805714fc0158721228d0cd640c84e0816f02cc05b415fa38e0cd4294851b0a4605740af417985c605e20d2c1a506a6078a351c01b011e022c1d1467f924a22ea2b9d2230ae61b6a136c26d083906fe30b81bf13910dc678983711e2919e66ad827b05023b5a31bcf991f3612fc7ce432b832e0caa313cb7916ea2dc45658b41142a2e04544815306d2229a1e5c3cb0e4516b658f80c315bd11ee31386370a590e8e10d88a2867f0064156895a8543152c351419197a62b6200ec5450cfe19e42c4856b003a2522090ca7714f211444da40ff97ce0a82041c0831e560cfc0908f2d1dba16b4790848108ea3ca40068f270d6e03fa041cf291dba06446d8803702423cb429e85ad1e4217741ed81d11c92013c44b8cd704ea3bec20885c11e4a06d42cc83a31076210c41f910d0e6e207c42585b90d6e003423d8f2718aa28bc1fe8009111e020a1d1cedd032236c444b8cd702423cb40e88e4904ea3bec05693450b5a3c84208804f0b8223e421c83db0bba14f467083a31e463bcc1ca83c0912f06440908f2d1b623b7479485dd0a7a16b4790877b0ef2212c87e8d050a0a16e435b88ea83a3074490e823a8323048479685ad1e423ca444b8e4908223c942cc890d001a1adc36e804b03e22424791806b07c211d40c88c5513420b545bb489782423cb42ee8edd0a7a16b4790803d050243843bd884b112e23aa486c5ad09023c82475c481001916b62d68db10496243476e8ef302423cb448a88eb1e5524562d6833e921b16b46d883d504ae3caa475c5dd131d22066a7919513e10cfe12b8db082433b7409083c7067e4c6c790433f872a04820c2ccf307c10486475833f1b6204840f3840f1e4a392476e81851e56220477d8d23121a3c8c1508773879e10943b98b19018628b2486c06b07c2061c6588903894a33d2440c27311024f143bb910d2616110c6b541219e423b7498d8185024123ae0c2841502423cac76e85371e4201141c887db0f0232f219fc33f1c92105479081851e560f64475433f9dba061405e8079190a348c19f89030a9a103c0b792d710fa10e4470433f830a3cac1ed89030a9a02f403c8c85067e3c8c1b8840f1e490cfe5d8816f0a421b3c2de891484d316a40f8926b0ae209a405a852d12560cfa481c1851e564d54790418584ae06147908db10b5b0f5c475418589023b74006854104ae36c41268ef300b61054724818504ae12041e38db10b5a0f4479145ad8aca50d40f885450b5923ae98d8edc91cf12848d648d18116064a45ac8ab0b05226e1b48c9e911319ac00648818a6e09cc1ce48618116023c01748478a6a48c23ecc5351101150e2a1804521c21dfc3ec8cc6810305d4040483788760eca418c66b270509e613c827f04e23c1213cceeb04f23b5a3c6c78d21311f9e46c84368f672e5456247ad95d621d48e047a59a0200aa3cdc535185d0c7e98683db063d1e363c6827f19c91e367b882791f491dd60e18ac2866b4c7419a47699b2a34cc6eb4765950229f412e8a70852b173414a47639a762d6a1b8c05d06e11b6e29688a10ad61b6a040d2d900160202290c6d30a41195e32b922a8ea335248fd43e180960f82397c355147d184e1098c52821b0df408641d983b2184a38ec5a512e11bfe1028bba8d931ab448146c189022ada35cc8af18d908c61188c068d2f08c44a344e98e1213a234ac3c7141901be2b2806e8cdb07fc90488d88c0f47f426445f58d2228c2135c58d04d517462c886c88b5f1c2c3838bc88b1f50c4a024577892a21820dfc5af1a323a740df8f188abf31ec46884ba8a4317fc688451784ba0d1c5bd44a7894e322c1ea83fe894f129c9f9827104fa0f5474444a7a80e0f54553425b8e0e096a230c7d119b50ffe7368f7904ee501a1e2cba508350ee655d8f9e86ff0d746b2437b8436237218fcdbb07aa36ca0e5c5dd195904b654989bd08a22a52090cf2107aa3caa071c2530baa10e40718435077233dc29081cb083a))) (q (q (ReplayFast.packedGroup 6 0x15944494045808a24aa013c027067d0c2e1028336830f0c2c0c3471d8a6a4eda2d1c5a30e3904161e881048d6b02cc46f4171842605c222ec1f108b90cde0fd83368acf159c51b451194da2ab21dcc8c70182113c322425184a20ee2266c01b196210041dd851f0a220e5c20c86b50dee482c26680df11e11ad620090eb283208143f0451f880206ac98088af19e2147c1cc86b5282a105a148c2911f4113c627884de902b34744b248098d3a238a3fcc0bd156a478a3f3d33305a51e96051896502ea0a623c2c3091a791da6056934c84fb251c3b4828104fa38620ecc8e1082d074e023889b152e07640e947739d9609cc81d476580361f9a171c71105c60af20bfc17f112d1cd612982570b051a0607183c283eb1e743df81f48ca719ec3408948803f194c4664015803e005448d425184a2004429a88bf0fb61e044168f7f0e6a03ec19345b181a2014a019c5b100651d8e5eb91c487ff501c1ff827104fa3a22396c3eb10fa120424182530e570b545b546ab8a7a35ca0e9d19f015a074c44888fe8d4b100c60b46a1a142429a343c7850fe119e624180828cc730443318c131fbd198e13f898c8cbb19ac90241db8aca076a015c66b00550a4e3b887a30525195e4a6902c8c131c4c30485c50b86006c18c825304aa189445789870abe087a304c6d30b8a006c8cb81ff15c1162630485890cee1c5400d85930b1622b401485c3107918262c4919703fe19dc38a801b0b26162c01486090b4630ea304c4390b4e20f22c4c589232e07fc00d8609003a0c92304c01b25ae223c21d45898e3232c210fc6cb043d161e98183f08acf49c45e2455d8e1e13ec8c885e2877f0bb41df455382ea1d92279c03f0f4913862c48762898f18b443243f7906a21aa1b8c8f70d4a1a842c34339953619720edc3e3222107560ea81db04190cce0228c6e8087010c02090e4865b1aac26343218aba13e214cc6791ab63bac1398f0484d34b0c3f8405f8b1a017a11bcd951b4636a44398d9284633a7474d8ea310e6397a04cd0831e3a0264847422f808209fc97e41e984ea29ea0e8c28109c1073e11d921d039d00261408008839750545638aa880e73c0477382751e9d01be1f489250822072c18b804f0a92006c03786f7115e074424184b30c12195c15584a304620b5446c807319ea2f4400f934c80df01bc21a41d188ea2cc2037c4a300dd072e2a4935723d616520aac87d102903261b191230d5249240f4409b90121e1a04cd08710e63e82019c33904dd00460aa8f110022391c01984111e2900ce0aa8f110e5a055478888eb1e3212fc22c83f302aa3c4401985490022391c30683e9082a3c7435b8099003621042ca88a30956213a04cc0330022391c0aa8f110aa6159c11782271de100ce0088e4702aa3c4420a81551e223b6c04d8f1d02aa3c440088e4708223c542cc8f191e3604e476d85dd1b5e09640e58cad1df209fc96e8f0f065e00cc67081271e2500ce1ed85310bba20ec41f87dd0642441c21183c11e25004676d81551e2200cc6d780110132026e12582371de10266199803382aa3c440e88f1b0a9203bc63382691e3a00cc78a8edb0a7a0a04126800904761b9c0648ef1078e0f443bb877f1df2311478987a90e82083c2b29145234202942ca809b0132003461b868711da10b4262815109e63104784403384d23c7476d8033275509a613481d11e3603bc0aa8f11081e0a641ef83708533103c78a809f1db61524019824d1de2016ca2087330e7a0a640628ef902de198c3898a311e321364519426982aa3c440e88f1b1db615241e88f130aca224c00685410dce2f8477c41d19db614dc03c857504b2055478881d11e3a15341ed86e71df2484c0b7840f06aa1804134837082ab0e241968f1b1db60554199c2571b5d07460e88eda865b3c441ea872a864316643fc87ed1096114c1fb84d70b7108de78d855b1e3a177423a84811e2e0034112822f1c8e094414082371e3108be2088f1906423c5210fc6cf0579061e00d85110a360cb2008cedb00223c4498d83d504ae3c6a008c04b04ae3c6c76d8537043e0f1c1e78415081e3c4c7238f15090211d40358f19001a3c5c12584bf0bd63bc42ad80110b423be41178d2313420f840c389031479087e1ca89711db6095c78d8415081e391c78a827304fa3be47878d23066622a478980ff0ee6087c65848a991520f824b8cedb04ae3c6c29b83eb082a391c1ce87770fba103c78a824b1de22a84789806b030e353a0aac1551e211cae76d931b1e21069610e81a48397168413a81ca837b1cac0de492590fa238245cc92507ae22e2449c3e301490026077853d073a224c3bf80092205256e00d88a283eb065c12e81f48edb2dfc3b6467f8b8a170c33f459fa07a3b341398fdc838f15042f581c7097e217c43387fd0f02167a4acc06d0911251e6d38d9504fe367a4a0c5410fe208e401b89951b79116e6ac889724b2019c22d43f58a7a1fc435b83f48eb327cc4f2875913dd1c963be850b0e4924ae01b93de924b42bc1e88e2890e701044394805900a2ea2463c8c70be2295426c8a5a90e71fc43bf87530eee1ff4439912709b644b248fcd59008e4e0448dd0e7104211fa48ac8d30b01243629f913c89fb4c7427e802704cd226e05692628f071e0c67042bf920a22a402942b7856e1b4c8e842b78da6) (ReplayFast.packedGroup 6 0x255c2db83850caa2e6c32282868c4f0b1419c89630c4205d413cc2790105188e31c8619814a12a45c3440d88ee120419b801d081912767c992fb20bd029643e80a488ab0824363849d09750296052856308ee0cdc34184850036151c96a8bd719622a7422a81ff04121a120c3c187254917be0218ede881b105c21080ff081916362408e01003a371c9b589b10111162e18c88610325149e98d8fac89e309cc7ec44b7896e0e545da44b790fa12d61878b6a894f06a41a04497896e12d4014447b899a0ee21efc63305a90e163098c4f12bd0c962a483df0ff50b2634d86990e4e23da0b4cbd702d2305a141c95317d908fe2288d5483d708fc8474077831e1634430401d850600742c580770036170c23d4077803a0cdc2c9858b064a0b2420980bd00360a0c2da85470c1a040c56384770d4a12c424284a910820b1403b8145977a2fd40f54077828a23e4635824d07de006c03b88d30ce10c9600e82c90826006c2c58593050616d42a3860d0da6040c56384b108ee0cdc25488410d4a0d1405e835d03d72ef419c8a4307661c1430981eb2516328a164c2830592006c31c81ca85930e5400ec283003a0c94a0a94350c460b22192c52703e10a0e141801d0d061d8a00ec3250da607c400e428384aa164c3a78589127908661088a8b22be1f82107c4d7043105fe3b387cd0ff22f8a024c705041e0e1435e402f8a26148c2d38c16804b0094839887d1896092c30c83c718ea220407f8979094e0dbc5b58cbf128a0be400d8c4b078e0d7ca0a80490316023c04585ef005e05fc974852f050505fe2f789450036312c1e3843509e216fc141404986be2b1ca0a801b18960f1c643817f0df6012421a84f11a7a0c2424b417f990e0d7c563894b0d1245942388d3d021205fc5594619878e312c12980a9008e034c00d821d10fa31d45b5942d06ba1bc40998cd88bdf2e0c2f7445b8316116a2f7cf31079e3ce22e7c7ff26da4ad479c434b94d22a341a58aae866b03f425f80970669145628a844d089e2aaa28ac9c50896270a26ac1970d262422205c8b105022bfa174cc8724b233a417443d18e2e50ea1b3c3e125590c3697d8dc6851b07c464441a392b210620b4c5652869045608a830f16150456585887d02d2198428a840b165229e4599828d09760e541868b3b0e1a085c0d18b1107a2137449683670faa045408d8b17052e18341a882d287a321f40b486610a2a102c25d801b13920874a16835d028a04cc378830305890d9e1868b3b10fa2ccc0cb834b0dc2479c07641a386522c5c1868b3b02d221f4599851514f2006c490891d034627242e786bc851b0c3459d887d166605a4386840b1652190428a8a7902a6006c17c82fb16162c441948b1716060d940d189c90d7a13740cb882322021efc453828d2429068e338942d06ba05140d18934861b05a428a8a7900360c3417c82fb16162c441af88e327de24ec8cb869b0b8a07f4461430d86ce2cb40b4851514f221f4599821708162ca400d830d0aea0f4458f83db079e308a1e8c3950e1a198410b85ef104e30d44e4836107a217e401443d1843a0d84912839508420e0c93d8997082e033c181876a861b0d9c596887d166605a4386840b1652190428a8a79042e4c64186911b1026046c1cd83d109b22c7c4e4839518fa0d8447c8bb5058a265c21d436790122c2a0b4c16916762ce4585835f062607366948589098d05a659c86271392145453c887d1666085c3848a8b09ba208c41287bf0ec2218c0b4834b0d26332c26a86e1039a485489585ed0c324da489d416988162ca4545882710161c2458b8b0b06a20ca458889f106ce055c22c840b1652145453c8153160603649948b2d02d24eea313d42f1615149625788808a2b12b4277419183222a72277c4b11101102e2508b1f13e2127c2268b32835f095467d4135863a169c1ca863107e232fc200808d01222a142778891095e0fc4049824b176a495c01481af026a21f4250840a89df0e5418e85a70c620fc465f8a8501220234049840108262ed400d84ef087607fc46e824b10fa12bc95084a12782495c168840b8c4e102c333852488172274205883e89df0e5418e85a70c620fc465f8a850122023420980ff176a006c28a843106da237446593b91ac10c761ca8bb5086a174c28a88650c62160c1f88093086a1bec21b820903fe081467b80ff07760c7420c866909420f1c95093c105e60b44277884e90cb10d428a8437041207fc1028cf701fe0e5418e84a1096212bc4328669083121968e686fb176a12249e082f309de2ed49fb83c7109f15a44c9931b1a0d20fe4948a168a2b14542a688c08a2b006c5da8515116a302228ac5151181197e32f8948907b27144e389b51376096c4db4831833222da3b6c1990ed91f8626e8b69018607323b9c1fb040631c48ce44298852229a380c01b1229086e09e821a822b04548d291348dd717fc30e46878e021dcc13a82811d0d17c64318886859739ac7668e510d0e3b02141c0f5190e05b496c40878506021a163c4811c3506be0c58257058e0b2c08d808d00360524257885908f212a403683c70fc216d40d78cbf06a20d7c19c8a4307660b145de87051086083c06186c90be220a43758a268fc30f1c44e8d0b035e32fc1af83b3058a030c463463d82b6234219fc53310610ade15b863c866f)) (q (ReplayFast.packedGroup 6 0x3e241c581310a421f442098f6b221a32847c342cb896e08040e286cf0d9616f4304813110fa01b49fb8b8684e708041ea81c50bf21b4c7c08485096e08047c58ed927ee1dd20e2c4b704021ab47bf800f0cd604ec1398ed8826312dc10086ad1efe39740e286d3001e19ac09886e8838b397425b82011f1617142e18f7f1f0207140f885f904ef272413b825f9a223daa0f8c1f10aea003c167890726450806100825f09063e0c139c00f096e3dfc1ea853307161f5c429866b08f22eb47c4425f84be080400784b705a23dfc991826f89562daa12fc25f072a3e0a12fcf8b0402003c25b8f7f04be080400784b71efe0f1c299826f1cba00fc1c887d321fa192c7ad866b0aea09cc28c84af0952290c12589330762101420081470d7509ce100826f07121062137c4b700da003c7bf825f85a212bc99142018a96080472e8415082605bc7c18f871f163dac563941504be328498592ed1f12108c21284bd0aee3e1212fc3d5221a1182100c54b0402169c2e342018902109a0dec6d31f1607147c0418584963d6a0b9cfc51ef225fc7b3412989020032092c19703f103a6074848881ff38a49918e2481f311c45c984ba81ef189456340e989464f0204dc78701361e3a062c5490b29027e21780fe812f02f407780a2812b347c294403ba4de3192006c40f096e08dc24183eb08ea097c12b8173013e00ec01e800d0a82025400882390eee443404b8f491e9a12fc1fc8425030a3d0204bc54104721de487e877d10a61ddc8868096812b08dc01d800d0a82120c1f5847504be095c0b9803d013e0df40258415096e1fc43bb877f0efa1de488687530e82214c87e80f9012a03140e0873f1ada318c5378125042a03dc0b68d590e5a08040948d0901d206f2100c969273e4152094c5411a1e19ac283840d243d03162a090d320fe025e687866b0a16141c90f857d08820fea04ac7f10eee150401e822501fa025496c400d890600341f5847504be103c12b8173007600f4112809f06fa012c04b94230a6e031407e885d25b21ddc04ac16d0e36015404a40c58a6e003486a81c11ada318c139800f0e5a1e2c81c40978906003401e809f04ae11d404b90d521b2070442e87770efe44343a0881f2741025e241800d013e095c04b90db10ba1ddc88687fd07fa142c46a409789061d2c006403b84be120c1f5847504ae05cc01d8fdd001a1d2c7eb403b813e103c12b8475090600ec7738ee51dd212fc04b87ef0fd644143ef84e70016061477084252765025e2418ee708ea3b9425f840f07f210940c28ee08077027c207825708ea12dc01d8fd91f3a3f443358533175a217c8868201030a3f0a01dc03b013e11d420784b7038204a47cd8637066a03f4893809710021cec3f680c5088e0fe2094c1c10076027c12b84750e9632947e9866b04de1fcc3f787eb0eaa1d0c42990fd01f204a409280c51a1e140c07b821501d2179c2f486b30de607e42ed883884df11d420782571fa608040c28fc084030f3c1004173882a12dc0b98e6d1cbe390c4528e6b1ce239a42998bad0bd620120b9c41505963b340068ec71da212fc07e853710ba4b643bb816d221a1ff439692ed02e63a3400785a9065e356413742cb882a12dc2a082cb1ca600447288e4f0cd617ac25f8bad10be219c3fe878108ca001441642cb8a82105425b8231078a3b2433582ca878b1fc43bc90fd0efa214c3bb910d008210542a688731d8619ac68785030a0e1ab4379921f088205bc9858e8484bf11d4241840f082a097c75f8ebd1cce3aec4398e4c84bf11d4241840f096e097c12b8403007a101c1e280111e7e151c7a243c58a821fc43be8853078a431c83d8bb321990f1643983c520f2430c2a3c3cf0cb9101e00690cf21a233ac86544039f323efc7e48fcf1f9a17ac33583cf1225097e207818580d60fac0258095030a12943404237881e105411b848321ba097c201854104721dfc20385a11bda09cc2a345a1a1ba150411c877f0e821ddc88685a10b4609cc6f8874b08ea37ba2d1cd6d0f1207046f8930b089204522d0cdb91b5a16849a784751b6d151e71980cb1b691036227857c880f15345f04403881e38f40068e350e9611d471b425f890608dc2078dcf1b56374c3a584751ba108062ac84250402097a11bc483082a369423a8236878b43447a2887321910e3e16a82d106a24b920b5c2bd02d6134a0dfc31b0b261c640df80430e550cde201843c837f01b4021833706260b3c085838f18ee14940df83c4871f16242d18630866f0c6c38c859316d506fe18d84830b26010c38c872a828b1734315411983ce06fa05cc0b9083502962288b008087010c2a3801b066e02940a28629050d010e24280a50962151c00d8337014a051414385ff197e0fbc23b8481003a1a0c20385b1023210ec37891c91a3603fc21183ef078e0954157824d0ad21bf40218ff71f42269c83640438022010c37e93d5071e2b94199838d0fb61ce430c840d25f63d8a30cced51dea09d4777440da5f63d741918dc0880f095405284a91a36051419b80a501fe1a0c254854700360a1c2ff85230902007412682f10ad2105c69a84010c4a310a143c6a50ba1051605284a9014a006c30c86290ba200742408417080e108405e84b1090a188c187840d07de1a0c3068627068a0d741a88a43058a2ef419c83b3028a) (ReplayFast.packedGroup 6 0xb9c913821702f6016c2a1803501f6277c50c83511456065c45588c9118a281452f80db08961c7a2a1c35d1431149e53082fb138e297c19984ad14b50cce258844b147108de4cb8526808b0ccc02285ee8037006c11b4541803617ea22ac01b08a90a1e00d828680ef006c03b402f803600ba29fc01b0b1514de00d88608397006c0e5451f8036147a171c01b05c514d600d86a48a5b006c46b437180360dc2293c01b0ae5148600d872082f3006c0bc43a380360e8a0c8c01b0321146600d866c8a17006c2e8450780361b6a281c01b0abd06a600d81a886f7006c1bd412f803604ba27ec01b0cb113e600d890688e7006c23944e780362cc226fc01b0e99051e00d814689a3006c32d430380360c0a178c01b05e1131e00d8cfc8983006c26844bd803624e2253c01b11b1126600d8c7a892f006c42c449180362f4a234c01b1875119600d86b888c3006c497444380361b02213c01b11b9109600d8840881b006c39343bd80360ef2205c01b0fe907b600d81ec83e7006c0f944078036137a201c01b11a50ff600d85f287eb006c45743ed803613020a0c01b02810eee00d84908743006c45043918036227a18ac01b11310b1e00d852c83d709d49a383a0824b07ac7d140ef86ca049202bc0ef00ad034e05480d28483006c3268651153908de2a59261115e087a065c2d900ca0902037cdc900de4bec708406f858e01bc70c8043046d01be16380431c3601bc6cf82810b6a120c041885b0efe032c70a406f858e105470c8315131602b40218e1b00de1da467f8e1509061adc47c8bdb14322db41ca84430892012218ac2c70086386c29e84111c2a384c35b831522250b1e01e8391001a38642ee811504fa10440368e13010638542cc83f5058d0e461c88e10862b21443c0885b0cf1032e13e80cb1b3d0c4e458840b06290c4620b898508410c067cf931b20d50a1636f88f917b508a6112822905090126180804916cd0c0658f83ed07fa2b7c43e8bbf07762ee41808a350b5a2d9c9f784030b122e3c26383470af62f12180cb1f07fa2b7c5e3834d10fa2efc38483bb17724a242d68a3480930fb41fe8adf10fa2efc25b831306220c049f78bc5152a2e140248bc6880718e430043ed87fa28d42d68b67068a0eec5dc83fd15be066443e835f07d90ff61fe8bc719922d9a1fecb1f07fa2d9c1ae88b287fb21f45df8a95042e0eec5dc84d70d22087451a8b6702920d741ab8b8f041e0d24411917d0f7e18343f343fb8f8e20ac10743bb90fa09de00d8cb12602100492284cd07764e7434e85bd08d209da1fcc04304b10fb65df8adf01da2f1a1f3c4810db909a6134850b07e90f3644684ba878b12dc09e856e878327442288ade873347643a88977248d00f601e872d073100f601e90a5001a0f1201ec5b5007a0f142088fad0a7a385c01b83c121c21dec42583c5213a444c24086a087830f147d6853d13121da403681b501064abc1e043c5a12e4f9c29343c188ea427a1ccd09725f63eb201ecfad214a14f43318ea9007a407c37385431c2e1cb484b403d9f5a429429e8ea9007a08ec331912117ce42721c8d3e72635011e00d80470b82129a1bec4811a29057e110815e867b0cbc27e43358152498a17bc46307aa25aa165c01b123247a406f40fd81fa2c8c61242c9950a0fc2149c369052503861b480e1278e1e8c3b84277a3aa1ae2139c5f51471097e2ac855b1ff50946085802484034db411987ff007a3ac20f8c8e7078105a68588e1f161a3cca09dcf772636409a096c4b7067900761288998801b006c2a684b700a21c4c1ca8cb1081e00340b4801d059204b2006c0510e260e542e1840f1962006c2a684b709061204483800d027614b4457856d121e1caa09dc0510e260e5434c812d91c62daa094c5150259003623a84810a9a120c00d84b7086e115403c800c80a321f42408050821701e409440518a9a103c563813b00a250542e392e9096e0e541cc88e128321cac34b849906de15aa028c01b00a2042c67888e08277120c09d41c5942a24dc08a41bd82ea21320c6c4b704b1061650c8a1309ae284209dc395096e1204168810590fa2daa007c1311f1a151409d843f02de3e1c7b581bd001e37141f683e71f063e145488184801f06f41e381311f1a04ec2a2816f1ed610fc7c380a7031a003c1f483e31f063e1429f8105289106f60988f8d02760a7a0c6c13100863e3209dc1311f1a010c09d800f0d5a04c47c68413081e39747c1803f121a1f6c3eb873910a6140c330818d12aa0f8c1f78f851b8a03bc1e6418d801e04ec2078f831f16104c72e803f121a1f6c3a18f8117fe097a09dc1311f1a12dc43e813b059e2e1c5b583e3063904ee7c5887d037a003c25b8f7f0276105472e82f7090612dc76c93f703822b2209dc6d11f06106429f801b02623e342a285c30a5a179445086ad027613e41e3818c82771ab4330813b00da3b620decf87003604c47c68545096e14742b185610aca243c7c28c17059e109434a8b87092e2d8a098c4b71efe15d410085c30b8a04c47c1840f0e26006c0de81c5120e003c0f8851d0cd61b443668a430b7a305a0e2c201096e17142e185751efe006c33f81bd001e07c4335835f142d06f60988f83082a397410085f90da606f413b8f80826308047c585c50b8614d413983c700360714165852d0bfa)))) (q (q (q (ReplayFast.packedGroup 6 0x50541e384b704b233e40228d3105ae12bc28f852f0a9600ac07782390eee1df488687bb021a2544806410d82d20bfc985865681df3ee46e58fbd1f6e3b7c7ca866b02ea1442015c04526360e343e887db221a1ef40158f9926163db2015c04505fe0bf415c81751baa00ac6ec40eda82a2b1c0eb835d0816009a06ec4b71a25013613b8229072a2b1c1a284b7026a340c06e83f107f2164c2858545087e25842d28c5d24d2476426f80bd0ee60b2c0268459032a054414b85b5058a0ce45de83b3148603b4141869306561f0c3e2880b0f2e4a6c144825d169d037613b8091011a0374924846f09810376a0a8ac704ee024404681f3081604d40e5839501ba106420484970995037613b8093096e50545638091011a07cc2058371072a1aa42c786f70dda1a2c37a82570b7e04d468183c70b6a02f4209806d099e04340d5815108b22a1414b850911d20bd40a782c506722ef41d98a43070a05c415c811f023a08ac4d7822504721ddc141832b0f861f1c40580ef253603745e642838f66289a115c5b526360a2c65a87950f2206e440587bf25364a8c5cb422984ee1b441af81410395068e2c984f882c32d845af84511411054625b82d1004d00b630985b502a200b401d8bfd09f620943b0816114a60534530416188a230845f8402d82a200b44ab85b502c2293c52d8a571492280492d86910c820da42e685f082c3184c061816116aa2fa45f78aaf06d203640a9876c82c3030c4ab86130b6a23948fb8bdf16e62a8c5a88beb1732054c2278351116e2edc0ca82a1005100b64ab81510c262b1c25b85b509f620943b0802d01861144610921716ea2fcc5cd822b0652183469e402d8b6a184c4ab84fb104a1e4c1148863104e202c41184b7059e058401684ed029a3034372868d0d1e183452389c114a228942ae82e5256620a41a880510eae417a0b0c957140a271c5268a5f06d2173432092b308962ef441a839b026a09ca0a8c6130b6a04540b0815108a227b40a689f482a31c2c30985b516562c9c59b8a7713de06640a9925b110a054458041618a8e2cd201dcbfb17ee0a0c52c4027820a068c60481cb026a0f741f283e3158e12dc12c858706da0af4219802705d6443c1064027857a1bec01d8105004e072c09a83e5096e0f8c12c83dd0b0e0adc56382f30406058426985b2859f2864508814d14250af601d81050346302401381cb026a0f9425b83e304b20f742c382b706de16fc1e38439057a081469182ed06860d8c50b81b50a3203d415c832714de4fac7dc42b985ca3ce498d8ee8856f04140e5813507ba12dc37a86f70872082428782f2804f04140e5813507ca12dc1f181a318120f7401d8ac7192a1244209840100a60c0c15b86f522ee009c67c42b7820a072c09a83e507ba0f8c64a803b0826014c18184b717ce0ec467c836d070e109c1b141a3895e041201dc105095e072c082813508f20f741d8893d00da068c2028401028e041449e81cb026a0f741f183c7096e285c68d803b1886042e085896e84a3326c46340bb844246740c980bb0629087e5e181e188a228e20e5cb8709524312097c6cf0da21c44604410b8b3e04ec421866b09e103e638585e281a712dc0ff9196819304bc0698c8701f2095c085821f04a21cd40e5891f05d20db41b7830914ea032489181e08397094425b872b04a2072c0844251825e03e4199421f825e18cc09780d3190e03e412b84b7039649645638784839704bc39a806700d610ec658412f81a63564643824b021612dc25d847103962dac10f82d5025e0b3c23c806700d6458437786fb0a1210ec34f942b0345087e5b580d30396092c25b84bb08e2321c07c854b090a18a40b782cd0572505422e80f901a635645b5941524c6110a0e5cb6b039603e4563824b096e034c25d84711ab2321c1b68d3d077613341bf41cb81f2034c48f810b0395034e07c824b096e087c2a59415158e12cc25280d3056e0dbc8d3865e81a703e410f808f02160f1406981ca843f023c0c5810b096e087c16a82d106ba034c12881170a6e02dc20c4359968e11444fd42518316042c244421f941603e4a0a897504ae094207cc5c30b8a092c12b810b096e156c6438503043e13e407c84bb0abe11e424a846b06b20094505455f89124584084421f8b8a170c2ad85031ab2042c2fc821f24c61064a0186091961156e25b855b0da619da2adc08f0ab62254069455b8316042c20c80b70a6e153408b84888a9b12dc9fb8b6a826b04d401781028a8f2cbc0a68b3c8a87171c974895c82af12dc21d81570a96160a05ac0b5129d14ce22689da8a4f1574290c3c108a21364518439994662d1c5db8b8d09722c7219bc61f0d96148430443338a96194a173cbe7073105fe0bf888285cb2224008427b815202dc20e417ba10a4234008908110e63e7a0abc2c707ea0cda0a8c36901b21dba07dc39501b701b421040cd84f6397201ac87d006a21d4407882f1442149c5308a5b01b6271c06680fb0af2297a06dca5b0e1a190c06686730a66054406d8a3882a3296c10b860d02a2055c17287b50eb605ec08d82e682af296c386854313be30d40ab84a11499055e2f68157173a1ff442f861a85cf4a84250845902ae293207dc4b11471036e2258a5e806b21f452d8035138e0ccc52f403594c221f452d875d0f6e28842938c4702a2) (ReplayFast.packedGroup 6 0x64266801d0032009c00980510051004e00984a50946005c00c80490ace16bc016824f104a218c02480170032087c22883c104e60e4a016c017003216d45e18bb715ba2394519402980520f5c01483db216d00a60648e2307aa032471c4027802e00641dc401d802612844404017802e004c25b835d18021bc40a493a711f2104c21c8176803712840094019802e18e425b801706be465c0ff858902f2330c38a85c500260a3401487e31961005e00980170b8617140e58019076a0b1c07b8013002e072c2e184a10b8a00641da83a1076e1c5427e8495096e10b49ce843318fa0b1c24d84990c021b64305836d135a08340d980ab001a106200cc013002e17140e586090e2a006414680d30fc5006625b8013002e072c30486011756170c2e284990d9a243c1fa81630562324200bc1cb020a0eb409a40138026005c08281cb158e0064974940d0a8607fc00d801d03921d3a00ec0170026009a00dc1cb096e0dd437787170036302200cc0170026152c0134017802600740538135014e005c25b802d003a12bc604801900da0d441ca8013282a0f1c02684b70832163c361843f0166456c52182c50142042a053c019029604dc00e806d072a0f941f1841901ba020e2168302805b0d74965401d8192005c00e8013003204dc0a5814309761c5c14f802d23ca0632016c4b70d1232c432784a702ad006600b8013009a05449e080510911005e00984b70a9618cc242848102de005c06484bb0d8e33740ad802d003202ec658402d8826039200bc4850026152c319804d0962040ca0a92e90b4e005c1f284430122023421a8ca7010616740538837177a0b141a6802c81070d7404140a7886a004c02680a1918e191441b8bbd04a2112426d8bce810708746358700802f120402184b707f2005c1218586802f12dc1fc80130206169c2cb854b25d25054258816f0902121431984770086183412382d70652005c096834506ba020c2118d02810708f468183c70026013425b813503ca10e41cd80bd0b3a035404180a112de0c0412886bb0c8a14342f0849281430e14009804d014205d46fd80a7005a1be471140a78026013435d8645118e114407987470e8a202c3ce92b3052a2d3a050c045014e4bec0b48f0b1e6e0a7479a40838b3a004c0268a67005a312441e402b88a229a200bc4b707f2004ca0a82470652040c2d385970a964ba425883c702de1204242863308ee010c306804d05860a9447d82eb0e060dcc01580170b62014c0d985810592108c1cd80a100de338c24e8877010502860228013009a12dc0108ad501d203b42288645027625bc13880a71f6e3f447ec80a11ba503b600984b7069603b497d8271120103b6022804d096e029c07681750c6e124c5ef40ed9ba6373c6e88dcb038612fc07e40a79dae3b7c771838d014e1fa2074c013009a12dc463883d027625bc1388ee702ea374a015c013282a152c97484b707f2091c15284810606340a010ccbb1a72114408a401d80262b1a00cc13f00a5004e077835f0b86171407680ef003212dc36983950c02163c00984d1003a12340d1850b078e33e4049806d1a3600842b48ccd13320c042f6931b0261004e076801901de1b4c1ca84b7003a31f40368419080a18041b686cd068a17142e1804d034600ac37d85c90862320c009810707e206cc2ba8905142e346c0b08031189e03a40e28923159503a62da84510aba2b2426c8a1080632de45098b3f09722dca015c0190b8603bc2e285e50d9a1b4423084b1004312dc00c85c301de1b4c2e281a3072a18042c7801d00da0f1c3568d1b0ad233344cc84f31a15007600c84b101de00641ca835f003203b42e2801d03220f1c07786d30b8612dc01083e307de0c7465f841318fa068c02982af096e2b242b4801112de07046854021803203b42e2801d032203bc36886d30b8612dc02684f92542249c9e08c7d0c022f841e38423096e285c56480210ad20b5c178824b192a00ac15c80ff0aa6195a010c4b7078e108c008896f0382342c209843707ca011467c82d70056410c83793bd1f2900760768019078e03bc36686d10da617142e184b7009a08246918c7d06be068c1ca92a1278208b4010892708e6142c2ce8d1b0ad200746854021886210cc18e401981de1b3436980ed009a043400c802109760b8c2188031001a03a42a640319aee357a010c4b701da006406485408033013425b80ef0da603b408e86010222005c63e8019036600c42ea8021078617141fa85e50b9203241a285c30d5a33d42078413057e12ec33084f90aea047c4d286151171047e2da80490732313c293411181da04742ea8021078603bc1b686d30b8a32fc54188cb0222139a010c0ed023a12dc07786d30c02171437d810d0042316c15884e708f2153208ec0c901de1b3436880ed0b8a12dc1908ce7087504361af80ef81da03bc06985c50b8612dc19b84f91a5a4b5c1cf40ef896e03bc33b84ba81df03b406985c31812119c23440ed81da12c465840ed896e170c2e281cb01da03bc08680291961043631c81ca81df18bc27084f881db0d7c0e5404d84ee013407684b102c903b613b804d01da5054563854b080e11dc21240ed81da072c097814081db18e434e89171811013613b8229072a01341f283e301ba100420c836d01da09dc1ca8401083201b48ed858f0846)) (q (ReplayFast.packedGroup 6 0x30e403c80af03da498c01f80111f763ecc00a825f1ec21e0c41d806505b21f747c183a9021e108c10e8700807f1c743cd87b0800b0014018c0e92629001612983ef000a02cc1484005849602742ee808d01220f941f583ef078e00c407380e91f8e3da40028e6f015e07b493181f7043a1f748798a650196108c007810f0e0100161f2809d0bba03a47e3824b1ed201941f783eb00620de4002803f0fb21f440318be71ef500c60748030800b092c04e809307ca0fac1f783c7000a002c07a8a85080a177405980311ed23f1c2ac87d9108e1f443ee90f30756327424582d705f61ad41118338813b024c1f283eb07de0f1c7dc8fc501c639b40738c2b0fa21f6c3ee90f30e86092c7b3915114ca32742458449051e0b5c5f3809d01ea031c54283ff06da1ad204ec3ef07ca0fac7dc80e701c639b47e2824b013a3d9a073c0e927b502760328227078e21b404e8be71ef1038e1f783e51f8a0fac7dc83c701c6092c7b380ad24c606d4073841318723f7c7ec85b707161f443eb87dd103a299422284e281cf3f342c28172815b02bc0568d4281c70fbc07180b31fbd038e1f783e51f8a0fac7dc83c70a76092c7b3838b0fa21f74532887d08460b12018cc031f75005612f857e800f014420881d703ba2f04250801507e2001c89f40158412014420881df01a211dc25480e9015e005463f80e7100e00c41a982b280632a1430682ad068a346c0b0803101c62e045ba82071681038e22881851432096c4fb40a7938620f44e384d71381014646d8361043a0144053899701c61044068806d062232bc18140e380a2475a06bc29510fe233a05dc39510fa02ec06b835d16d5035e05d821d08220e5443e8cb1009e035c21c9225094d035e37884b5180102ee208839510fa32c444080bb009e10542ce80df269a1da447e8765094e12f467a86fb0de21bdc24d816b09ea0ee41b686de81ab005c1a680948177120420a83e7180a0d846ab934c816f02942db8048814b029443e8bc2814b07840244095812a11342278bf8813f045404cc0a513c1025652f844b14b5023e2e581448117113c2258a588113073c71240879baa17746eb408581b2085445d407f872a04a202ac39105dd010606c80d704c5008e07a83268023007400d80110082008c6ac805500d64e044b6926b13310156020906b004a01242ee80b320d9008e020906b0116023c01180490bba41b425680128047010401284ad0046060c009896d187e0cd41d1809f082d004600d801d0082220400e906b002204542bc844f095627ca008c01b003a41ac0208f950c0a01fc02a806b20ca00443bb87dd10d2108c0aa4011873a463474b845b002101fe00e906b00360104256824b1fea3e5430293811d2e01fc1ce87770fba29cc0aa89e9084608545328c23093e2c6a020c0e920d641b42ee83c71f2a18140e78e97010a30fc0e98011049601040d88ff4810b17741e38085002246343bd8779109643f487d85ba810b0f1c0e78e9703a640342cd88490142419200ec01b010e022404a8257003a3e7c2088e9f210a07442418010803b02542ee83eb016e1204025825700920f3c208808500d60f84050847501320074541816d002203d41188d21002e07047ce4085810a3a6483882810f9d026625683e0812b120412b908d0bba02541e7841120ee3a8c84483e10142086c00881c1095a005a04ac3eb009102261f5848104ae026484685dd011241dc1e78048811312047d18483002241f41f580bb1d461cb4054804104ae4234025800d00d60f8423a818f030602240928c7f065e025205dc59904ae03dc846409988ea120c00883eb0902095c04c83e102f617740248085079e09a48384099894a12b40c1848307d6012c00680d504f60e5c43880e319ea2a0c2328205256e2daa043c00d0902120c23a8098803703b41868e01001a004400d8c1f010d0226298934a8037006c6e3830d1c0200347068e0b0bba02242cc8e05082225cc28040898036371c1868e01001a383470585dd0a6216e442887810fe2021e2408e0e8037371c1868e01001a02ec7078c1f1c1a021c00d8d9c810f0c34700800d0176383c60f8e0d0a7202240438a970ed200440da8041102e03ba044ce09061a38040068e0d1bce371c044853d01fa367407f80110822381408180bb1c1e11f460f81011c0d040e1868e01001a02246e38e0d1bce166c70585dd1a4903fe1868e01001a02246e38e0d1bce166c02080ff01760f4c70540ff9b8e01041868e01001a383429e8de71c1e307c0f540fd9b8e0c34700800d1c1a379c2cd80fd0176383c60f91de81fb371c1868e01001a38346f3859b1c1603de2ee89ea81df11d4703408781de383c1868e01001a38340438e051c1201bc6e3822f04fe00440e3847d1c0d03be18684811c01021e043801101db0c342418e00810f01bc08d830d1c02003470684111b3a079c04340e98952004a072c4af16d618b418b801312b503760e684b71a51035600981d880ef060c03b40d3896e1b8a064c25725a502ee12a858c8053144c01440b390fa004a053c0510705003e0078f8e814301ac22f405d82da0e12028d20d002501361a381f4805b01741e440298a4614d2013c2050a31007609e837a803714f411d872523bd00661058ee88027006c0098019053d004e00d8012802f18ec22585328027) (ReplayFast.packedGroup 6 0x1240be84a109621ab468180390952108c200817508a6258c6e9802706ba094204bc011082209341248071008a2f9c00d8c3f1a6a26441c687d321fa317c04b8c931eda3e84148859b1a0a13fc0be89810aaa155c38286b107ed025e5f38249002210441268991263630fa03ac2d3004d00460388be7015a092c0518299002209344b580970e4610842b8807507ba062204bc3db0646156439987390e621cf442287791a0a21747bd8e6f036e1a1a008cbe700e202b417c824b0f4a00c401c844f012e028c14c824d12d620cc2ee8e6f00224c6c23186750c8e3b12038c24d17ce21f400980cb080a01b437180e301ce0754038814681cf032c2028be710fa004c03686e306da1004013835112fa125a071c87d00262f9c065806d12d602b4211842f0e46092c051938d0fba1f4441d8a9f067e118c24383128197031c43e8cb0818f03a407d40af86ba009a056c24912c9029e2008cb0802b1c5c9338014813b114450d4093a6362e4498d83a51ae10246002833480ff011c02ac351004d011e023806d0349011e036804f0b3a018c023871706ea07ec0fe837700aa4d9445e824500fe4b6c1ad81c880ff018c90d83bc80ab013c1ef8047809e018c02180470dda0dd4110807f00aa09640028d58811b045411f875880ab013c03180470dda1bdc354835b06ea088401381ff0496015203fc04f00c6011c3768375044207fc1ad86a90dee010c9318259004e015602a871906524c0c21d80910589018e16a8026809f0c3c013402b805600c2023c59d00aa011ca0587190c920c143948d44808f167402a806301be01540218047009e1f9404682590c921bbc1df841e809f037c023804319de004c02a834103f606a412c8375009e1bbc378807f004e4cc498186fe8123004c13c86df0c4221dc4b1408d81be1f9412c807f8a361924998824680c70c1418787290c92351202ac71300261cba028c329004d00e608a887d00262aac02a8aa5007229ac19c812900fe475c20b927300a22ac426b806306d601b4142406390fa01545528115007229ac0948013067249ec0138671285a0684378830280732aac01880c3002601fc01c8ab10e120d3494440398062030c26c80390e5e105c5f18a8f07e6181a02ac87d00a900e61a38027151e18e46184031936a21f40948039136600c44e089c309b2184c0098063138e0e548eb84170e5e02f41f989bb099247f48e74063807226cc01889c1138a0d340bf92788063271402a8c15006226fa02ac013067218fc09440398072009a018c441006100e61ae940b199208740a4867106ae069c0534031895226f2013c87d007204540318055142e00e450a8b4101b2004c013844d00922e1c0188acb011a208c026872f16c102363868c350a5a2dd2013c0391702015450b8b6b170e023410e8039004e018c009863f23ae49ec5ba80cf244a129c26b8bdb0dbd02365c38b6b0072018c0098acb038a0d342bd863f16e901ee00283cc804f00e45c38027036a071450a8063068a2d045b5808d16ea01ec28b876116c220941aa820f17010236009863e804f00e450a806306d62b2c63e8b81068a0d4c5b08b8706da2d040138b7507f649d2013d20b0802069c17386f7099e06ac9048c3d004e0fb421e407b838a2b2c5f18b7480cb1a4c0cb836500ca0b8416e81f9260901963498365111601843e482db1995018e01c8b7880c3084426a4055895e2daa01cc039142e12bc01c826f142d00e643e8b6b094201540098b6b170e18fc50883951426018420b803909b20144564403980262dac1ca8061082e0fcc3568055141e19045c3863f1422284c38580390bba018c413882310de204433784c90c1a1804504406396d6004c2158031159100e63208b6b072a2e1c2118cd5002642e42588005137238ec0a98217007213ec1c688270fa21f5c405886f0fba214c95981bb271a0a6c337406180aa283c320806100c617344fb406380262dac5c3863f030a28645088a131afa12c427482171371018602a8a190b6e278a02ac87d00262dac5c3863f10fa2dac250887d16d611445b980550962114443e8b6f150e08540a9806115922c240cc801308a2254c5be8b3f0b9a0364149872f04ba0582030c45110fa054c10a864116d6004c38580311a362df42db8691167e0da42e680d9000620d4484880d10f64a6c26186be80ab21f45b5845116de19045b980130e16015401891d71a362df405e86910c22183c2588a87042a054c59f83690b9a0364001888b121220343a487a7033a066c95980f322e221fc03d826100c10156306887d16d611445b98013159200fc5be8953161100fe1ca8715082e108405786d50d3248dc2ce85b28063014409c402da15a3cec0168e26802b0c2428440119d6e3a847378da7005a3952003c7ab0dad00161f5800501d21082002c031015e094c002808d03da0244931840300da0054410809307de01e4125805510fa31444778011007e02bc00f8bcb000e4a8202ac031015e094c002926300da0fbc03c88ef0022092c0578253012202340f6811700aa100c049887d18a200fe2578568802b02bc931821d03c500161f283eb07de0f1c0028115049603a461c80151f7200fc0568a8524c603d40da806d064e3ba201fc41b17ce25aa00ac0e907d61084074800504960234048825307ca0fac1f783c7262a))) (q (q (ReplayFast.packedGroup 6 0x1d840538a4b14ba28a4520864108524aca053c4dd0186473c5ca408f93b6111c57440038076114401d80230962313c02e85b7088a12bc5fe84a1000a00c404780a7139e27744ea89cb0d26000a053c5b701660d34370814d0c7e2892047ca230dc2274a02ec03b095e2ff401184b1189e1284047805d014e29845268031145619040a98197015629140708a04815712bc5fe8a2b016618fc5028d3f14a9029e01d84af00462ff4228808f89ee02cc57e8a5f1746030c1a38197074e191431f8bbc80bb13dc01189cc807712a4257805d007602cc0478347014e2d5452d8bf909722f6431f8bee811f023c01d8ba1014f02cc0758026811f00ec05984b10e5e2fec5578055009e01fc059802706522e2c17d861680bb00ec01180b315f201743978ad080bb008c4ec8abf01b22bd42e684a115da00ec57c924d04ba1e8440584b1095e29a457b805d02a64a6c1498459032a067c88a8af0807700ec01184a9157e2bd42db870709422bb40598005096212bc5348af700061a44578863f0765000e32085cd06d2000c41a880d10aa023a01dc4a90962009c356803b16a6295c2508be5004600e40a980a717d6191441840a796a602cc31f8bd509d62e7c1a88cee8077013c2db80b3000200141e3803b04b20fe41f183e901b600b201dc03b017a029a047d2b30156178a01dc03b0942023c5248641140217342db8707069a02cc1458791114e289c03f91d6811f00ec2db834d0166000400283c701861124056828b0f26215c05880730aea0f8c07c8f69011e3f1a058c0b306d63eba056c001000a02b40278258815b02cc0008005078e0f8c1f4804304aa00b40368e771d6e269c759402d8d4e4c6c016906c807712bc35680b3007618fc5214023804602bc05986e3043a351a011c04f10fa0344067807f25ba01b405d821d036a02cc0568257000a30e46588027285a0d7416a86ef0f1a09e404b83fd0dd6008c25340ad80da00041fc8d5d004d02ae1ca92a8814f0e5407140a18906038a045c35f004d017e02480a70a41012e241800a8067296c2db8a56803f00cc02f804b003e01b405680b304ae3182019c0ad003e01b4025805f014202cc231803306d6022c38b86891a5e25ac32883ca814302cc0218d2f01420df202fc01f090a022c019836b00be1c5c05986890c9a193c0258551234202b42c183d12822009202fc04b003e01b4019808b0e2e02cc33e80b91981012e241801f80be00cc1b5808b0e2e02cc025801f00160cf4197942f0ed209b200fc01f015502a600083f88097007c02f803306d6022c05680bb096612ac05987a50a29007e019836d0116017c259836b0e2e02b4059800104ae012c064916307c2247c6ac801f0c9a01a4033847f12220cc41be800a80bf02a405a805f0066022c38b867b01623302054c0b50116017c0658043006602b405982f7123e02a429b40b580be02ae021803306d601ce000825880bf022c013803306da01cc1b58001001602ac02f8471117a0a9c4988209011612ac0568c750876174c206405f80660dac005808b004e0d44039836d0e2e02b4059838f00be08240ed861d191e4c7412b8d17261e26ac21b405f80660dac005808b00e6009c33e871706da017ca1780ad0166095c05a8d3d0b3a318205ac07300660db404582570156083405986a706d6002c38b80ad0bca148c26285d7086622e44d292c5128102ae019836b001602cc045802706a20db40398717015a00041018205022622f430e85090616095c9878c610156201c1bf407380660db41b5808b0e2e02b447b83d10d120c24326800b0662268c012402b805600e2019c08b006601cc1298c1d012101ce019800100e500ce04580ad016600cc13e83db037e198a019c0b30dc6022c0568253016206fc9a280330142120c0124033812e018c01981c8816302c405a40c189020332039c0c107f201ca060c0c1011503362418062811702b443e808b019903ae31c9408819b2fdc2268a5c815b21f42b380ad285e009a056c0cd015a0244073c48101c702cc21040cd815a094c2b3825701660c2438b86890c9a0334084848300ce15441208cb0819b009c69e80cb8966321a060c317004d02b62b38001015a0c6c12c40ad816615d4021825512b606fc024834506b2173426680a5016e0124060833b176e114451840a384ba0a240268790800321f400040198902002a007cf6b019a003a000c0010032004c20e40198176006204bc2cd004d01ce036806280e303440678a8280b324040ba897a80330004008c0b3082d002e1688026800302cc1258011082201c45f380010016507c76f400b802210440008097049a002c59090bd1c4e2c347dd400b88222f9c9fd8be70822177400582751be62c346f5400b882223d46e5804902ea12c401c4001802210441268c3900e201145f3913d0fa643f40008279063e01cc005801908221774024817d09421ab468184a9080202bc322400b80e200443ed87810822093461c804504723baa000c0110822093461c8071008a44f43ed8755012e02f497d88f500023f7c6eb8fdb196605d440c91250f5e0a2c07880eb001601643cc8123037207e2000c0110822093461c80970146104497d88f500e2011489e87db0eaa37540ba80010f5d028e0088411049a025c97d88f5187201c4022913d0fa61fdc87e8be70bba) (ReplayFast.packedGroup 6 0x1dfc3a989911a4e0c7c016c175264d00660278009003100762ee8d050a0a3492004c027061e0024060800905760e54004808f002a096400080648013009c1878027003a052400e821d034a00240168133007100b600e8009054a005403183f9048601c4351401d803a002402e4021a32e32649bb401d8012018c021803d004e502c4e481150b9e1df43e5802d00760a5c01f812100420074356862d069e1d640cb8451161e021459a403f822a00540b68803014201d46a640218012009ca058121003a00840238013022a018c3198759047e046201ec015015100b6151800900c6010c40d8015060e018c1fc80010242007431c8020803b0054037803d26aa06b2004c03f0012004616180268013007405980592636009c00480590d4e0054008824d00fe0d7c96e804507c6000c050802d022a177c2548053822a164c2c88575052e0b149368287017e0a9c5714045802a019404980b7189a30fa008c6a7002a011411c877f0e6e009c0048059052e154412c823d00020454029836f00fe0d741af803b1392173406b879f0f82016c67c82ed05d6131c2d5801080b72c4c66580a480b34bec02d824d0012016c01383c70d4e0054022823900ce1ddc3be801f004643cc3dd83510cc2037c2ce92dd17ae34f461f8d7105ae11c464e82fd1aa642b402c8f3080cf0f1c032c87d1101016e00a8073022a014c353801513220c7c227808080a70054020ce270bba3892004c009003b0aec0134009801223bc00e4009803a03a400e805307c61a9c00a804504721dfc39b83c7005a0104004805b1d2d010600e83c700a60f8c00a802d000601141a282971b42153c70f93a51bd601040f44053802a0964029801c80b7392c1918eae80a7009c00a855100a60fc420d81f101060aac24840579b420224713401d803a015c21040418d4e08e43be87bb0efe1d043bb9109002a006c60d8da11c4e38a46f585df0bb207ac740826525c201043578211199601943e082ff0cca221a02bc0130e260a7a00ec0b3002a01cc00e92bb003a005403982010efe1cdc2df8057217e38948358f39264205d4191805b10f242ac7fe83812169015e00e8049002a17748368f3b1d66015c713401da5f6007485f90bd1d623ce40e890b6803b005459080151322005465485dd07b619ac3558da0802b009c00a8143000a21f400a8069090e094c03c801d00264964033845b1ab2095c4408cb117b60262034c013002a4964035845b04ae017c20d8be700d1017e1c4805e802b094c002801480c319040a98060802b21f400a405f804a4c6a00ac07d017601f4240825700fa00542598079003a004c16a835102be026444040158902458c6ac8c8705aa002c1b6801508fe017c1bf407d802601f403f888125ba4bec3c6835d012101f6009841b17ce4bec034c01308c6220200ac3510029017e8b1806906ce12ec1cb846d0a050136001804d0026017c04586dc80bf010c65880130e5e2e9c00081b509020044210859d01be07b403e83f9133e1b7c187805f16c9013601d80d9018632c40268049014a02dc228834d12a6028c5c691db176d01362268095009a02aa04ac095036a0354226844f196200ec061800100fe476c23d8beb033222dc013835106520c3c74a8e7505be2e22055cb8d089e2e7a026c03b01b2030c10881b5009a1d7c23d91ce814312c425480030241027e1108319016600048d3815d19a214a43778375068a0d8c161848f058214fca0e84f50006205404cc31312d619ac00f403b8142026404f8b05140a2d6401d844f1691028604f87131602027c3898b53140202c401d809f8142026404f80ab01160372055c0a10cc2007c582409f89ee039404c80031609026604c809f10fa280404c80ab0b6e1c1c00980ad157e23942248b51169618fc058c44f168d02b6011809990fa0264055cb53022a027e04f8661014f000c00f40a18142027c053845116b1029e01384f7002603aa050c9e11406000c22589fa813f027c4f08023140616dc4e58213069a1b840a680a113f2476c4ff409f813e11440118114813f027c2288ac0813f027c228844d0962012204fc027013e114449f894304322d1204fc30f06a20ca403f809f08a22d5a04fc09f00021144061834d1cea29fc5a18e9505b21f5204fc4f7013d0286222845113f9023e1f482550086120c2a4825700c6002c0478325018a2f5c272887d004e0db41b7835106be11d41968455030e1872047c4ab0cc2007c440403f90fa120c036803e80eb01d40a183c706321c64658831904421b1c1ba86f108760f1c18c8221094a18f46a94075863208841ba86f1078e1c64686808f032650840ac8c750142444428e8bc1056a01d2050c6c70875023e18c805d80da1c64241803e807300e4031403f8026108201cd417012d000e001807f01ce000c03f80a1007e00e417c8062807f0e54001807f007202cc56d80b301a6259a01cc055000702cc011800300721c54295803e8073000c31a84810c4a010c000800500720dac1fc40398e2a02cc000922322e6141c11b869d075e0c42001c03b0942008c05984b1095e313c5fe805d000600e404780a715a6276c5778ac10d260d240a986c5033e18fc57940a781660d3454584dd104620943df8761014e030c61091cf0c7e2e6a053ca29253e280a047c08f1516209c41188251016)) (q (ReplayFast.packedGroup 5 0x60413586e2801f198400386a700aa027c01a85b7003200b49b08014801b000c00f8661004615d40b684bb035e003452f89db143e13740b3400d82da004c225800d016e0092005c01314ae296c01989d9004a0d340f7800b00aa289a002c0130002010c1268005000f022c38a80211862001a002c001049a0014008801b022a27bc387816d11021d642c883e3058a003c01482f0800b006c08a80010aea00ec2e68451166e149459a80d90086004c12683691102001407d8062800b085408a8707015e01544e48c0b000a1eb458740118b262202004c04d0012114400b804880132b742278af4800b0454385804100a22c9c0308b148003004c002816d0442028400e8001004601cc0488183005614a437189650132026c008800905b20bf43dc87a90bee11dc022402b8316008c0488055012e1b8c01f8076803b13bc002401b822a02846a68115003a4652002c01300a6001400080030046096400f8d59012201ec00d802b05f6003450f804d159900ae018804d0055003600f82fb001a112c2278a1c8037185c4b2805504cd003600f82fb013a180a002c053000a00340638880801b048408a8013001a006c02381750bba00ba00dc1150026012a006c039003605d40064005822a01ec002808d0eb200e42288d2b1639014e33080a70a49009e0218062801f014c01340098012003a025c009010d001e0038026808f0024148404580123062020c8f3004d00fe1548026807b00247b8403980123e7a01bc0091b8500be0048eea805b00247dd402580123e8200dc0091ba900660048f68802b00246eb400d80123ba2005cfaf001302cc00a8019005a00241e3931b1c4e14f41e3931b00320054001800b046a010c3bc8e2521fa177487d8d248013013c00a800900160fe4093800b005a010c00c8015004a017c020804880170034027800900da002a006c0b3001a023c210400d806e004c254804f002a09640048127002a00dc0068ccf009e005400680130e26096400080190036009402f81551c3a3894017865d0b8e152c7144037802a00b400c8037078e4c6c02b4037806e013c00a82590012049a01bc02d00320054012805f00ad00b6240804f0012012a00cc0b3003201b421084830031007622781148033013c00a800900160fe4021801d003200dc98d8389002a0f1c8b483d9005a242a01bc04f0012002c00e801900864d547a9402d870204ac86b4019809e0054004800b07f2000400e8019209a3cec0de906c803b4bec00c8039009e0054004800b008600dc1fc800104661de487e877f0ea60074180904b005a3ce201cc019009e0054004800b008600dc1fc80010466) (q (ReplayFast.packedGroup 1 0x10c126800704ae023c01d80230006007c33084e50012002c006803100220154007815f1452297c4ed825d09d61b2401b845700790046110802700da) (ReplayFast.packedGroup 0 0x9e21f400280130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29825 : (runProg 6 (evenMask 217) (s29825,get4 s29825 0) p29825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [27, 40] [30] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h40 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29825 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3701,Z7411,(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R (R Z4809 u72 72) u87 87),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1899 102),Z5890,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2952 113),Z6819,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3876,Z7675,(R Z162 u20 20)⟩,⟨Z1095,(R Z4967 u26 26),Z1095,Z1095⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6160,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3109 108),Z6936,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z423 1),Z4186,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1421 96),(R (R Z5323 u86 86) u87 87),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2510 49),Z6448,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7078 u110 110),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4558,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5585 u26 26) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2671 u20 20),(R Z6696 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3496,(R Z7216 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,Z7442,(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4837 u72 72),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5996,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u106 Z2994 106),Z6842,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3990 u72 72) u87 87),(R Z7727 u110 110),(R u1 Z206 1)⟩,⟨(R Z1260 u26 26),(R Z5044 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6203 u82 82),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3162 127),Z6980,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4303 u86 86) u120 120),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1452,(R Z5381 u86 86),Z1452,Z1452⟩,⟨(R u113 Z2533 113),Z6524,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,Z7118,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),(R Z4700 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,Z5704,Z1783,Z1783⟩,⟨(R u49 Z2719 49),Z6721,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3539,(R Z7236 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,Z7488,(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R (R Z4880 u72 72) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z2036 40),Z6063,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z3024 63),Z6882,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z255,(R (R Z4040 u72 72) u120 120),Z7768,Z255⟩,⟨Z1320,(R (R Z5099 u87 87) u120 120),Z1320,Z1320⟩,⟨Z2301,Z6248,Z2301,Z2301⟩,⟨Z3199,(R Z7023 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4358 u87 87) u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1497 u95 95),(R (R (R Z5428 u26 26) u87 87) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2550 49),Z6568,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,Z7142,Z3378,Z3378⟩⟩,⟨⟨Z689,(R Z4746 u72 72),Z689,Z689⟩,⟨Z1814,Z5784,Z1814,Z1814⟩,⟨(R Z2779 u38 38),(R Z6748 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3591,(R Z7259 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3843,(R Z7639 u110 110),(R u1 Z101 1)⟩,⟨Z1027,(R Z4903 u72 72),Z1027,Z1027⟩,⟨(R Z2105 u42 42),Z6108,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3071,(R Z6906 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),(R Z4126 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1351,Z5156,Z1351,Z1351⟩,⟨(R (R Z2370 u38 38) u42 42),Z6328,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),(R Z7044 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4424,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1542 96),(R (R Z5529 u26 26) u120 120),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2621 113),Z6619,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,(R Z7178 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R Z719 u110 110),(R (R (R Z4784 u72 72) u86 86) u87 87),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1848,(R Z5854 u120 120),Z1848,Z1848⟩,⟨(R u40 Z2876 40),Z6773,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3645,(R Z7291 u82 82),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3716,Z7422,(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R (R Z4814 u26 26) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1906 102),Z5942,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2958 113),(R Z6825 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3881,(R Z7684 u110 110),(R Z167 u20 20)⟩,⟨(R Z1100 u24 24),(R (R Z4976 u26 26) u120 120),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6168,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3119,Z6943,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4260 u26 26) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1427 96),(R (R Z5336 u26 26) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2516 49),Z6469,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3267 63),Z7095,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z605,(R Z4580 u120 120),Z605,Z605⟩,⟨Z1712,(R Z5647 u120 120),Z1712,Z1712⟩,⟨(R u84 Z2682 84),Z6704,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3505,(R Z7221 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,Z7450,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4846 u72 72) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1983 40),(R Z6016 u110 110),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u106 Z3001 106),Z6847,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3998 u72 72),Z7733,(R u65 Z221 65)⟩,⟨Z1267,Z5050,Z1267,Z1267⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6212 u82 82),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3166 127),Z6989,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4316 u26 26) u87 87),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1468,(R (R Z5405 u86 86) u120 120),Z1468,Z1468⟩,⟨(R u113 Z2537 113),Z6536,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z7124 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),Z4716,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1788,Z5763,Z1788,Z1788⟩,⟨(R u113 Z2733 113),Z6730,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3553,(R Z7240 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R Z7593 u110 110),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4890 u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z2040 40),Z6079,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3036 63),Z6890,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4047 u72 72),Z7805,(R Z271 u38 38)⟩,⟨Z1330,(R Z5111 u26 26),Z1330,Z1330⟩,⟨Z2319,Z6264,Z2319,Z2319⟩,⟨Z3203,(R Z7031 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u106 Z504 106),(R Z4366 u87 87),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1509,(R Z5472 u87 87),Z1509,Z1509⟩,⟨(R u113 Z2570 113),Z6580,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,Z7160,Z3397,Z3397⟩⟩,⟨⟨Z693,(R (R Z4752 u72 72) u86 86),Z693,Z693⟩,⟨(R u40 Z1819 40),Z5788,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2806,(R Z6753 u82 82),Z2806,Z2806⟩,⟨Z3596,(R Z7266 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R Z7648 u110 110),(R u65 Z116 65)⟩,⟨(R (R Z1071 u86 86) u87 87),Z4917,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u106 Z2110 106),Z6124,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3082,(R Z6911 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u40 Z357 40),Z4138,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1369,(R Z5169 u120 120),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6340,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),(R Z7050 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4458 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5562 u26 26),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6628,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z7186 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4789 u72 72) u86 86),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u108 Z1858 108),Z5859,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2917 49),Z6782,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3661,Z7296,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R Z7430 u110 110),(R u1 Z15 1)⟩,⟨(R u15 Z760 15),(R (R Z4821 u26 26) u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1957 102),(R Z5963 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2976,Z6829,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z183 84),Z3885,Z7688,(R u84 Z183 84)⟩,⟨(R Z1151 u24 24),Z5013,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2212 u44 44),(R Z6184 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),Z6969,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4268 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1432 96),(R (R Z5349 u86 86) u120 120),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u113 Z2525 113),Z6488,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),Z7108,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4636,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1736 u42 42),Z5671,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u84 Z2689 84),Z6712,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3527,(R Z7226 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3765,Z7458,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4863 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,Z6027,Z2019,Z2019⟩,⟨(R u106 Z3005 106),Z6855,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4010 u72 72),Z7745,(R u65 Z232 65)⟩,⟨Z1282,(R Z5055 u120 120),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6224 u82 82),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3185,Z6998,Z3185,Z3185⟩⟩,⟨⟨(R u106 Z489 106),(R Z4324 u87 87),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1479,(R Z5411 u86 86),Z1479,Z1479⟩,⟨(R u49 Z2542 49),Z6548,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,Z7128,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),Z4730,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1798,Z5774,Z1798,Z1798⟩,⟨(R u113 Z2744 113),Z6737,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,(R Z7247 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,Z7604,(R u65 Z70 65)⟩,⟨(R u84 Z1006 84),(R (R Z4895 u72 72) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u40 Z2050 40),Z6091,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3050 127),(R Z6897 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4062 u87 87),Z7816,(R u102 Z291 102)⟩,⟨(R Z1338 u82 82),Z5134,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2344 u110 110),Z6288,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3218,Z7035,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z518 15),(R Z4384 u26 26),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1527 96),(R Z5499 u87 87),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2593 u82 82),Z6592,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3417,(R Z7169 u110 110),Z3417,Z3417⟩⟩,⟨⟨Z697,(R Z4758 u72 72),Z697,Z697⟩,⟨(R u40 Z1825 40),(R Z5829 u120 120),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u63 Z2826 63),(R Z6758 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3632,(R (R Z7279 u82 82) u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R Z7656 u110 110),(R u65 Z128 65)⟩,⟨Z1081,(R (R Z4938 u26 26) u86 86),Z1081,Z1081⟩,⟨Z2125,Z6136,Z2125,Z2125⟩,⟨Z3093,(R Z6916 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u40 Z371 40),Z4152,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R Z1389 u95 95),Z5183,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6404,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7056,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z573,Z4476,Z573,Z573⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5574 u26 26) u120 120),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2636 113),Z6664,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R Z7192 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1867 u104 104),(R Z5866 u120 120),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2927 49),(R Z6789 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3668,Z7306,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,Z7434,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),(R (R Z4825 u26 26) u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5984,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6837,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3978 u72 72),Z7695,(R u1 Z195 1)⟩,⟨Z1248,Z5032,Z1248,Z1248⟩,⟨(R u108 Z2223 108),(R Z6195 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3151 127),Z6973,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,(R Z4298 u86 86),Z455,Z455⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5374 u86 86),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u113 Z2529 113),Z6511,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7114 u110 110),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4684 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5698,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2706 49),Z6716,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3533,(R Z7230 u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,Z7478,(R u1 Z39 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4867 u72 72),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2027 u104 104),Z6040,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3010 106),(R Z6878 u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4032 u72 72),(R Z7764 u110 110),(R u65 Z239 65)⟩,⟨Z1287,(R Z5084 u86 86),Z1287,Z1287⟩,⟨(R u108 Z2287 108),(R Z6231 u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3195,Z7008,Z3195,Z3195⟩⟩,⟨⟨Z496,(R Z4352 u87 87),Z496,Z496⟩,⟨Z1491,(R (R Z5415 u86 86) u120 120),Z1491,Z1491⟩,⟨(R u49 Z2546 49),Z6560,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,Z7134,Z3359,Z3359⟩⟩,⟨⟨Z678,(R (R Z4737 u26 26) u72 72),Z678,Z678⟩,⟨Z1810,(R Z5780 u120 120),Z1810,Z1810⟩,⟨(R Z2774 u38 38),(R Z6744 u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3581,(R Z7254 u82 82),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R Z7629 u110 110),(R u1 Z90 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4899 u72 72),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2083,Z6099,Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z6901 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4104,Z7841,(R u15 Z308 15)⟩,⟨Z1343,Z5149,Z1343,Z1343⟩,⟨Z2352,Z6311,Z2352,Z2352⟩,⟨(R Z3226 u110 110),(R Z7040 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4410 u26 26) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1533,(R (R Z5507 u87 87) u120 120),Z1533,Z1533⟩,⟨(R u49 Z2597 49),Z6600,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R Z7173 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z708,(R Z4764 u72 72),Z708,Z708⟩,⟨Z1834,Z5834,Z1834,Z1834⟩,⟨(R u40 Z2862 40),(R Z6763 u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3639,(R (R Z7287 u82 82) u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7661,Z141⟩,⟨Z1085,(R (R Z4949 u86 86) u120 120),Z1085,Z1085⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6148,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3099,Z6931,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z411 1),Z4174,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨(R u40 Z2468 40),(R Z6436 u110 110),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3255 127),Z7070,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4500,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5581 u26 26) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,(R Z6691 u110 110),Z2664,Z2664⟩,⟨Z3489,(R Z7199 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4801 u72 72) u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1893 u38 38),(R Z5870 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),Z6809,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3691,Z7343,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,Z7412,(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1900 102),Z5906,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2953 113),Z6820,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3878,Z7676,(R Z164 u20 20)⟩,⟨Z1096,(R Z4971 u26 26),Z1096,Z1096⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6163,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3111 108),Z6937,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4254 u86 86) u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u84 Z1422 84),(R (R (R Z5324 u86 86) u87 87) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2511 49),Z6456,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,Z7079,Z3264,Z3264⟩⟩,⟨⟨(R u108 Z600 108),Z4568,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5613,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2672 u20 20),(R Z6699 u110 110),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3498,(R Z7217 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,Z7443,(R u65 Z26 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4841 u72 72),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1977,Z5999,Z1977,Z1977⟩,⟨Z2995,(R Z6844 u110 110),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z3992 u72 72) u87 87),(R Z7728 u110 110),(R u1 Z211 1)⟩,⟨Z1262,Z5047,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6204 u82 82),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3163 127),Z6981,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4304 u86 86) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1456,(R Z5393 u86 86),Z1456,Z1456⟩,⟨(R u113 Z2534 113),Z6527,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,Z7119,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z646 79),Z4706,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1785,(R Z5706 u120 120),Z1785,Z1785⟩,⟨(R u113 Z2727 113),Z6725,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3540,(R Z7237 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7568,(R u1 Z44 1)⟩,⟨(R u84 Z951 84),(R Z4881 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z2037 40),Z6064,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u63 Z3025 63),(R Z6884 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z261,(R Z4044 u72 72),Z7770,Z261⟩,⟨Z1321,(R Z5105 u26 26),Z1321,Z1321⟩,⟨Z2302,Z6252,Z2302,Z2302⟩,⟨Z3200,Z7024,Z3200,Z3200⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4359 u87 87) u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1499 u95 95),(R (R Z5440 u87 87) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2551 49),Z6571,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,Z7144,Z3380,Z3380⟩⟩,⟨⟨Z690,(R Z4747 u72 72),Z690,Z690⟩,⟨Z1815,Z5785,Z1815,Z1815⟩,⟨(R u102 Z2787 102),(R Z6749 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3593,(R (R Z7261 u82 82) u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,Z7641,(R u1 Z103 1)⟩,⟨Z1046,(R Z4905 u86 86),Z1046,Z1046⟩,⟨(R Z2107 u42 42),Z6112,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3073,(R Z6907 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z341 79),(R Z4130 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1355,Z5166,Z1355,Z1355⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6335 u110 110),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3235 63),(R Z7045 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4432,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1551 u86 86),(R Z5543 u26 26),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2622 113),Z6620,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3454,(R Z7179 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4785 u26 26) u72 72) u86 86),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u108 Z1852 108),Z5856,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2881 u24 24),Z6778,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3647,(R Z7292 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,Z7423,(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R (R Z4816 u26 26) u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,Z5956,Z1911,Z1911⟩,⟨Z2961,Z6826,Z2961,Z2961⟩⟩,⟨⟨(R u84 Z175 84),Z3882,Z7685,(R u84 Z175 84)⟩,⟨(R Z1102 u24 24),(R Z4978 u26 26),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2189,(R Z6172 u82 82),Z2189,Z2189⟩,⟨Z3124,Z6944,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R Z4262 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1428 84),(R (R (R Z5337 u26 26) u86 86) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2518 49),Z6471,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z7097,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4584,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5649,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u84 Z2683 84),Z6707,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3506,(R (R Z7223 u82 82) u110 110),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7451,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4848 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1984 40),Z6019,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z3002,Z6850,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z225 65),(R Z4000 u72 72),Z7738,(R u65 Z225 65)⟩,⟨Z1271,(R Z5051 u120 120),Z1271,Z1271⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6219 u82 82) u110 110),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3175,Z6990,Z3175,Z3175⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4318 u87 87),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1470,(R Z5408 u86 86),Z1470,Z1470⟩,⟨(R u113 Z2538 113),Z6539,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,Z7125,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),(R Z4724 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1789,Z5764,Z1789,Z1789⟩,⟨(R u113 Z2738 113),(R Z6731 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3555,(R (R Z7244 u82 82) u110 110),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,Z7594,(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4891 u72 72) u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u40 Z2047 40),Z6080,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u63 Z3037 63),Z6891,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z272 u38 38),Z4052,Z7807,(R Z272 u38 38)⟩,⟨Z1333,(R (R Z5112 u26 26) u120 120),Z1333,Z1333⟩,⟨Z2338,Z6272,Z2338,Z2338⟩,⟨Z3208,(R Z7032 u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u106 Z505 106),(R Z4370 u26 26),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1510,(R Z5484 u87 87),Z1510,Z1510⟩,⟨(R u113 Z2572 113),(R Z6587 u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3412,Z7162,Z3412,Z3412⟩⟩,⟨⟨Z694,(R (R Z4753 u72 72) u87 87),Z694,Z694⟩,⟨Z1821,Z5823,Z1821,Z1821⟩,⟨(R u63 Z2814 63),(R Z6754 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3602,(R (R Z7268 u82 82) u110 110),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,Z7649,(R u65 Z118 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z4918 u120 120),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u106 Z2112 106),Z6128,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3086,(R (R Z6913 u82 82) u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u40 Z360 40),Z4140,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1381,Z5178,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6343,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7051 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z562,(R Z4460 u120 120),Z562,Z562⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z5563 u26 26) u120 120),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2633 113),(R Z6659 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R Z7189 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4791 u72 72) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 Z1859 108),(R Z5863 u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2920 49),Z6783,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3663,Z7297,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,Z7431,(R u1 Z18 1)⟩,⟨(R u15 Z762 15),(R (R Z4822 u26 26) u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1960 102),(R Z5964 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2986 u42 42),Z6831,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u84 Z187 84),Z3886,Z7689,(R u84 Z187 84)⟩,⟨(R Z1153 u24 24),Z5017,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2214 u44 44),(R Z6185 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),Z6970,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4274 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1433 96),(R Z5353 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2526 113),Z6492,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),Z7109,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z612,(R Z4638 u120 120),Z612,Z612⟩,⟨(R (R Z1737 u38 38) u42 42),Z5683,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u84 Z2693 84),Z6713,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3528,(R Z7227 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,Z7459,(R u1 Z36 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4864 u72 72),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2022,Z6028,Z2022,Z2022⟩,⟨(R u106 Z3007 106),(R Z6859 u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4012 u72 72),(R Z7755 u110 110),(R u65 Z233 65)⟩,⟨Z1283,Z5056,Z1283,Z1283⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6225 u82 82),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3189,Z6999,Z3189,Z3189⟩⟩,⟨⟨Z491,(R Z4332 u87 87),Z491,Z491⟩,⟨Z1481,(R (R Z5412 u86 86) u120 120),Z1481,Z1481⟩,⟨(R u49 Z2543 49),(R Z6555 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,Z7129,Z3353,Z3353⟩⟩,⟨⟨Z669,(R Z4733 u72 72),Z669,Z669⟩,⟨Z1801,Z5775,Z1801,Z1801⟩,⟨(R u113 Z2745 113),Z6738,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3577,(R Z7248 u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3823,Z7611,(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4896 u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u40 (R Z2051 u38 38) 40),Z6092,(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R u127 Z3051 127),Z6898,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4066 u26 26),(R Z7837 u110 110),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1339 u82 82),(R Z5135 u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2345 u110 110),Z6291,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3221,Z7036,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z519 15),(R Z4402 u26 26),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1529 96),(R (R Z5503 u87 87) u120 120),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2594,Z6595,Z2594,Z2594⟩,⟨Z3418,Z7170,Z3418,Z3418⟩⟩,⟨⟨Z702,(R Z4760 u72 72),Z702,Z702⟩,⟨Z1828,Z5830,Z1828,Z1828⟩,⟨(R u127 Z2846 127),(R (R Z6760 u82 82) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3633,(R Z7280 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,Z7657,(R u65 Z129 65)⟩,⟨Z1082,(R Z4942 u86 86),Z1082,Z1082⟩,⟨Z2135,Z6139,Z2135,Z2135⟩,⟨(R Z3094 u44 44),Z6917,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z374 u24 24),Z4169,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1390 u95 95),(R Z5184 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6412,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z7057,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z576,Z4494,Z576,Z576⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5577 u26 26),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨Z2645,Z6667,Z2645,Z2645⟩,⟨Z3465,(R Z7193 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4797 u72 72) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,(R Z5867 u120 120),Z1871,Z1871⟩,⟨(R u49 Z2929 49),Z6790,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3670,Z7331,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3745,Z7435,(R u65 Z22 65)⟩,⟨(R u79 Z785 79),(R Z4828 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5989,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6838,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z199 1),(R Z3980 u72 72),Z7696,(R u1 Z199 1)⟩,⟨(R Z1256 u26 26),(R Z5033 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2224 108),(R Z6196 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3152 127),Z6976,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,(R Z4300 u86 86),Z459,Z459⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5376 u86 86),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u113 Z2530 113),Z6512,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7115,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z631 15),Z4694,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1765,(R Z5699 u120 120),Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6718,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3534,(R Z7232 u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R Z7484 u110 110),(R u1 Z40 1)⟩,⟨(R Z889 u26 26),(R Z4877 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2028 u104 104),Z6043,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3011 106),(R Z6879 u110 110),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z244,(R Z4034 u72 72),(R Z7765 u110 110),Z244⟩,⟨Z1315,(R (R Z5085 u86 86) u120 120),Z1315,Z1315⟩,⟨(R u108 Z2293 108),(R Z6232 u82 82),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3196,Z7010,Z3196,Z3196⟩⟩,⟨⟨Z497,(R Z4354 u87 87),Z497,Z497⟩,⟨(R Z1494 u95 95),(R (R Z5416 u86 86) u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2547 49),Z6563,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,Z7135,Z3372,Z3372⟩⟩,⟨⟨Z684,(R Z4739 u72 72),Z684,Z684⟩,⟨Z1811,Z5781,Z1811,Z1811⟩,⟨(R Z2776 u38 38),Z6745,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3585,(R Z7255 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,Z7631,(R u1 Z91 1)⟩,⟨Z1023,(R Z4900 u72 72),Z1023,Z1023⟩,⟨Z2095,Z6100,Z2095,Z2095⟩,⟨(R u127 Z3062 127),(R Z6902 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4108,(R Z7850 u110 110),(R u15 Z314 15)⟩,⟨Z1344,Z5152,Z1344,Z1344⟩,⟨Z2358,Z6312,Z2358,Z2358⟩,⟨(R Z3227 u110 110),(R Z7041 u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4412 u26 26) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1536,(R Z5517 u26 26),Z1536,Z1536⟩,⟨(R u49 Z2598 49),Z6607,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,(R Z7175 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z709,(R (R Z4765 u72 72) u120 120),Z709,Z709⟩,⟨(R u40 Z1837 40),(R Z5835 u120 120),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u40 Z2865 40),Z6764,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3641,(R (R Z7288 u82 82) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z152,Z3873,(R Z7663 u110 110),Z152⟩,⟨Z1086,(R Z4950 u86 86),Z1086,Z1086⟩,⟨(R u106 Z2170 106),(R Z6155 u110 110),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3100 108),Z6933,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4176,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R Z5190 u120 120),Z1404,Z1404⟩,⟨(R Z2477 u44 44),Z6439,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3257 127),Z7071,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4502 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5582 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2668,(R Z6692 u110 110),Z2668,Z2668⟩,⟨Z3491,(R Z7200 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4803 u72 72) u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),Z5871,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),Z6812,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3692,Z7353,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3704,Z7413,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R (R Z4812 u72 72) u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1901 102),Z5918,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2955 113),Z6821,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3879,(R Z7682 u110 110),(R Z165 u20 20)⟩,⟨(R Z1098 u24 24),(R Z4974 u26 26),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6164,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3113 108),Z6940,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4256 u86 86) u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z5326 u86 86) u87 87),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u49 Z2514 49),Z6460,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z7080,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z602,Z4572,Z602,Z602⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5614 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2673 u20 20),(R Z6700 u110 110),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3500,(R Z7218 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,Z7444,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4844 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1978 40),Z6007,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z2997 106),Z6845,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z3994 u26 26) u72 72),Z7730,(R u1 Z212 1)⟩,⟨Z1264,(R Z5048 u120 120),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6209 u82 82),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3164 127),Z6982,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4310 u86 86),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1464,(R (R Z5394 u86 86) u120 120),Z1464,Z1464⟩,⟨(R u113 Z2535 113),Z6532,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z7120,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R Z4710 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1786,Z5707,Z1786,Z1786⟩,⟨(R u113 Z2731 113),(R Z6727 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3542,(R Z7238 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,Z7577,(R u1 Z45 1)⟩,⟨(R u84 Z952 84),(R Z4882 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z2038 40),Z6068,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3030 63),Z6886,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4045 u72 72),Z7794,(R Z269 u38 38)⟩,⟨Z1324,(R Z5107 u26 26),Z1324,Z1324⟩,⟨Z2303,Z6256,Z2303,Z2303⟩,⟨Z3201,Z7025,Z3201,Z3201⟩⟩,⟨⟨Z502,(R (R Z4360 u87 87) u120 120),Z502,Z502⟩,⟨Z1500,(R (R Z5451 u87 87) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2568 113),Z6572,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3392,Z7149,Z3392,Z3392⟩⟩,⟨⟨Z691,(R (R Z4748 u72 72) u120 120),Z691,Z691⟩,⟨Z1817,(R Z5786 u120 120),Z1817,Z1817⟩,⟨(R u102 Z2796 102),(R Z6751 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3594,(R Z7262 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,Z7643,(R u1 Z104 1)⟩,⟨Z1048,(R Z4907 u26 26),Z1048,Z1048⟩,⟨(R Z2108 u42 42),Z6120,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3075,(R Z6908 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z344 79),(R Z4132 u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,Z5167,Z1364,Z1364⟩,⟨Z2401,(R Z6336 u110 110),Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R Z7047 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4452,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5547 u26 26),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z6623,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,(R (R Z7184 u82 82) u110 110),Z3455,Z3455⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4786 u72 72) u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u108 Z1853 108),(R Z5857 u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2912,Z6780,Z2912,Z2912⟩,⟨Z3649,Z7294,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3722,Z7424,(R u1 Z11 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4818 u26 26) u72 72),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1923,Z5959,Z1923,Z1923⟩,⟨Z2965,Z6827,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z177 84),Z3883,Z7686,(R u84 Z177 84)⟩,⟨Z1145,Z4998,Z1145,Z1145⟩,⟨Z2203,(R Z6175 u82 82),Z2203,Z2203⟩,⟨(R u63 Z3125 63),Z6945,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4264 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1429 84),(R (R Z5339 u26 26) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2520 49),Z6472,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3270 63),Z7106,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4632,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5668,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2687,Z6708,Z2687,Z2687⟩,⟨Z3517,(R Z7224 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7452,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4860 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,Z6020,Z2015,Z2015⟩,⟨(R u106 Z3003 106),Z6853,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4002 u72 72),Z7739,(R u65 Z226 65)⟩,⟨Z1273,Z5052,Z1273,Z1273⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6220 u82 82) u110 110),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3177,Z6991,Z3177,Z3177⟩⟩,⟨⟨Z486,(R Z4320 u87 87),Z486,Z486⟩,⟨Z1471,(R (R Z5409 u86 86) u120 120),Z1471,Z1471⟩,⟨(R u113 Z2540 113),Z6540,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,Z7126,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z658 79),(R Z4726 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1796,(R Z5765 u120 120),Z1796,Z1796⟩,⟨(R u113 Z2739 113),Z6733,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,(R Z7245 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3814,Z7595,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4893 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u40 Z2048 40),(R Z6087 u110 110),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z3045 127),Z6893,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4058 u86 86),(R Z7812 u110 110),(R Z273 u38 38)⟩,⟨(R Z1335 u82 82),(R Z5124 u120 120),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2342 u110 110),(R Z6280 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3212,(R Z7033 u110 110),Z3212,Z3212⟩⟩,⟨⟨Z506,(R Z4374 u26 26),Z506,Z506⟩,⟨Z1520,(R Z5494 u87 87),Z1520,Z1520⟩,⟨(R u113 Z2573 113),(R Z6588 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3413,(R Z7167 u110 110),Z3413,Z3413⟩⟩,⟨⟨Z695,(R (R Z4754 u26 26) u72 72),Z695,Z695⟩,⟨Z1822,Z5824,Z1822,Z1822⟩,⟨(R u63 Z2815 63),(R Z6755 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,(R Z7269 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,Z7650,(R u65 Z126 65)⟩,⟨(R Z1074 u86 86),Z4919,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2115 106),Z6131,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3089,(R Z6914 u82 82),Z3089,Z3089⟩⟩,⟨⟨Z364,Z4142,Z364,Z364⟩,⟨Z1382,Z5179,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6344,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7052 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z565,Z4466,Z565,Z565⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5565 u26 26),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2634 113),(R Z6660 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R Z7190 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4794 u72 72) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1860,Z5864,Z1860,Z1860⟩,⟨(R u49 Z2921 49),Z6785,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3665,Z7298,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,Z7432,(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1969 102),Z5968,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2987 u26 26),(R Z6835 u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z189 u72 72),(R Z3894 u72 72),(R Z7693 u110 110),(R Z189 u72 72)⟩,⟨(R Z1154 u24 24),(R Z5018 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2217 108),(R Z6188 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3139 63),Z6971,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4276 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1434 84),(R Z5359 u86 86),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2527 113),Z6496,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7110,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z618,Z4678,Z618,Z618⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5684 u120 120),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2694 u120 120),(R Z6714 u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3530,(R Z7228 u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,Z7460,(R u1 Z37 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R (R Z4865 u72 72) u120 120),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R Z2024 u104 104),Z6032,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3008 106),Z6862,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4018 u72 72),Z7756,(R u65 Z237 65)⟩,⟨Z1285,(R Z5078 u86 86),Z1285,Z1285⟩,⟨(R u108 Z2285 108),(R Z6227 u82 82),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3191,Z7000,Z3191,Z3191⟩⟩,⟨⟨(R u106 Z492 106),(R Z4338 u87 87),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1482,(R Z5413 u86 86),Z1482,Z1482⟩,⟨(R u49 Z2544 49),(R Z6556 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3355,Z7131,Z3355,Z3355⟩⟩,⟨⟨Z671,(R (R Z4735 u72 72) u86 86),Z671,Z671⟩,⟨Z1808,(R Z5776 u120 120),Z1808,Z1808⟩,⟨Z2753,Z6740,Z2753,Z2753⟩,⟨Z3578,(R Z7249 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z7620,Z88⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4897 u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z6095,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u127 Z3056 127),Z6899,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,(R Z4068 u26 26),(R Z7839 u110 110),Z300⟩,⟨(R Z1340 u82 82),Z5136,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨(R Z3224 u110 110),(R Z7037 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4406 u26 26),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u96 Z1530 96),(R Z5505 u87 87),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2595 49),Z6596,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3420,Z7171,Z3420,Z3420⟩⟩,⟨⟨Z703,(R Z4762 u72 72),Z703,Z703⟩,⟨(R u40 Z1830 40),(R Z5832 u120 120),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2849 127),(R Z6761 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3635,(R Z7281 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,Z7658,(R u65 Z130 65)⟩,⟨Z1083,(R Z4947 u86 86),Z1083,Z1083⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6140,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z3095 u44 44),Z6921,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z406,Z4170,Z406,Z406⟩,⟨(R Z1392 u95 95),(R Z5187 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6416,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z7066,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z579,Z4496,Z579,Z579⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5578 u26 26) u120 120),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2647,Z6671,Z2647,Z2647⟩,⟨Z3467,(R Z7196 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4798 u72 72) u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1885,Z5868,Z1885,Z1885⟩,⟨(R u49 Z2930 49),Z6791,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3689,Z7333,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R Z7440 u110 110),(R u65 Z23 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4834 u72 72),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5991,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6839,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3986 u72 72) u86 86),Z7709,(R u1 Z200 1)⟩,⟨(R Z1257 u26 26),Z5035,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2241,(R Z6199 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R Z6978 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z460,(R (R Z4301 u86 86) u120 120),Z460,Z460⟩,⟨(R u96 Z1439 96),(R Z5378 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2531 113),(R Z6520 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z7116,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z633 15),Z4696,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1770,Z5701,Z1770,Z1770⟩,⟨(R u49 Z2712 49),Z6719,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3536,(R (R Z7234 u82 82) u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R Z7485 u110 110),(R u1 Z41 1)⟩,⟨Z917,(R Z4878 u72 72),Z917,Z917⟩,⟨Z2029,Z6044,Z2029,Z2029⟩,⟨Z3013,(R Z6880 u110 110),Z3013,Z3013⟩⟩,⟨⟨Z247,(R Z4036 u72 72),Z7766,Z247⟩,⟨Z1317,(R Z5087 u86 86),Z1317,Z1317⟩,⟨Z2295,Z6236,Z2295,Z2295⟩,⟨Z3197,(R Z7012 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u106 Z498 106),(R Z4356 u87 87),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1495 u95 95),(R Z5417 u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2548 49),Z6564,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,Z7136,Z3375,Z3375⟩⟩,⟨⟨Z686,(R Z4741 u72 72),Z686,Z686⟩,⟨Z1812,Z5782,Z1812,Z1812⟩,⟨(R Z2777 u38 38),Z6746,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3587,(R Z7256 u82 82),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,Z7632,(R u1 Z92 1)⟩,⟨Z1025,(R (R Z4901 u72 72) u120 120),Z1025,Z1025⟩,⟨Z2096,(R Z6103 u82 82),Z2096,Z2096⟩,⟨(R u127 Z3063 127),(R Z6904 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4112 u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1345,Z5153,Z1345,Z1345⟩,⟨Z2364,Z6316,Z2364,Z2364⟩,⟨(R Z3228 u110 110),(R Z7042 u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4418 u26 26),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1538 96),(R (R Z5518 u26 26) u120 120),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u49 Z2606 49),(R Z6615 u110 110),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3439,(R Z7176 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z711,(R Z4766 u72 72),Z711,Z711⟩,⟨(R u108 Z1846 108),(R Z5836 u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u40 Z2871 40),Z6769,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3642,(R (R Z7289 u82 82) u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z156,Z3874,Z7666,Z156⟩,⟨Z1093,(R (R Z4952 u26 26) u87 87),Z1093,Z1093⟩,⟨(R u106 Z2171 106),(R Z6156 u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u108 Z3105 108),Z6934,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4178 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),(R Z5191 u120 120),(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6440,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u127 Z3258 127),Z7072,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4504 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5583 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2669 u20 20),(R Z6693 u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3493,(R Z7201 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4805 u72 72) u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),(R Z5872 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),Z6815,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3697,Z7359,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3706,Z7414,(R u1 Z7 1)⟩,⟨(R u79 Z750 79),(R (R Z4813 u26 26) u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1905 102),(R Z5938 u110 110),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2956 113),Z6823,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3880,(R Z7683 u110 110),(R Z166 u20 20)⟩,⟨(R Z1099 u24 24),(R Z4975 u26 26),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u106 Z2182 106),Z6167,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u108 Z3114 108),(R Z6942 u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4258 u26 26) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1426 96),(R (R Z5334 u26 26) u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u49 Z2515 49),Z6464,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),Z7081,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4576,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5628,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2681,Z6703,Z2681,Z2681⟩,⟨Z3503,(R Z7219 u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7449 u110 110),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4845 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1980 40),(R Z6015 u110 110),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2998,Z6846,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z3996 u26 26) u72 72),Z7731,(R u1 Z213 1)⟩,⟨Z1265,Z5049,Z1265,Z1265⟩,⟨(R u108 Z2275 108),(R Z6211 u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3165 127),(R Z6988 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4314 u26 26) u87 87),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1465,(R Z5404 u86 86),Z1465,Z1465⟩,⟨(R u113 Z2536 113),Z6535,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,Z7122,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),(R Z4712 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1787,Z5762,Z1787,Z1787⟩,⟨(R u113 Z2732 113),Z6729,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3543,(R Z7239 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,Z7587,(R u65 Z62 65)⟩,⟨(R Z969 u87 87),(R Z4889 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 Z2039 40),Z6071,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z3035 63),Z6889,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4046 u72 72),(R Z7804 u110 110),(R Z270 u38 38)⟩,⟨Z1326,(R Z5110 u26 26),Z1326,Z1326⟩,⟨Z2318,Z6260,Z2318,Z2318⟩,⟨Z3202,Z7026,Z3202,Z3202⟩⟩,⟨⟨(R u106 Z503 106),(R Z4362 u87 87),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1508,(R Z5469 u87 87),Z1508,Z1508⟩,⟨(R u113 Z2569 113),Z6579,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3394,Z7151,Z3394,Z3394⟩⟩,⟨⟨Z692,(R Z4750 u72 72),Z692,Z692⟩,⟨Z1818,(R Z5787 u120 120),Z1818,Z1818⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6752 u82 82),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3595,(R Z7263 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,Z7644,(R u65 Z115 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4916,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2109,Z6121,Z2109,Z2109⟩,⟨Z3080,(R Z6909 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4134 u26 26),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1366,Z5168,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6339,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z7049 u82 82) u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4456,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5548 u26 26) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z6627,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R Z7185 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4787 u72 72) u86 86),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1854,Z5858,Z1854,Z1854⟩,⟨(R u49 Z2914 49),Z6781,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3651,Z7295,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3724,Z7425,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R (R Z4820 u26 26) u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1956 102),Z5960,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2966,Z6828,Z2966,Z2966⟩⟩,⟨⟨(R u84 Z181 84),Z3884,Z7687,(R u84 Z181 84)⟩,⟨(R Z1150 u24 24),(R Z4999 u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2210 u44 44),(R Z6176 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3126 63),Z6960,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4266 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5348 u86 86),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u49 Z2524 49),Z6484,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),Z7107,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4634,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1735 u38 38),(R Z5669 u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u84 Z2688 84),Z6711,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3525,(R Z7225 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,Z7455,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4862 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,Z6023,Z2016,Z2016⟩,⟨Z3004,Z6854,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z227 65),(R Z4004 u72 72),Z7740,(R u65 Z227 65)⟩,⟨Z1277,Z5053,Z1277,Z1277⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6223 u82 82),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3182,Z6992,Z3182,Z3182⟩⟩,⟨⟨Z488,(R Z4322 u87 87),Z488,Z488⟩,⟨Z1478,(R Z5410 u86 86),Z1478,Z1478⟩,⟨Z2541,Z6547,Z2541,Z2541⟩,⟨Z3351,Z7127,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z659 79),(R Z4728 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1797,Z5766,Z1797,Z1797⟩,⟨(R u113 Z2743 113),Z6736,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,(R Z7246 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,Z7596,(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),(R Z4894 u72 72),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u40 Z2049 40),(R Z6088 u110 110),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3049 127),Z6895,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4060 u86 86),(R Z7814 u110 110),(R u102 Z282 102)⟩,⟨(R Z1336 u82 82),Z5128,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R Z2343 u110 110),Z6284,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3214,Z7034,Z3214,Z3214⟩⟩,⟨⟨Z512,(R Z4376 u26 26),Z512,Z512⟩,⟨(R (R Z1522 u26 26) u32 32),(R Z5495 u87 87),(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨(R u113 Z2575 113),Z6591,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3415,(R Z7168 u110 110),Z3415,Z3415⟩⟩,⟨⟨Z696,(R Z4756 u72 72),Z696,Z696⟩,⟨(R u40 Z1824 40),Z5828,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u63 Z2824 63),(R Z6756 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3620,(R Z7271 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,Z7651,(R u65 Z127 65)⟩,⟨(R Z1075 u87 87),Z4920,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2116 106),Z6132,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3092 u44 44),(R Z6915 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u40 Z366 40),Z4144,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1388 u95 95),(R Z5180 u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6348,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),Z7053,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z567,Z4468,Z567,Z567⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5573 u26 26),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2635 113),Z6663,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R Z7191 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4795 u72 72) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 Z1864 108),Z5865,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2926 49),Z6787,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3666,Z7305,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,Z7433,(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R (R Z4824 u26 26) u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5980,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6836,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z194,(R Z3976 u72 72),Z7694,Z194⟩,⟨Z1235,Z5030,Z1235,Z1235⟩,⟨(R u108 Z2218 108),(R Z6192 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3140 63),Z6972,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4294 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1435 84),(R (R Z5360 u86 86) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2528 113),Z6504,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7112,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4680,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5694,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2700,Z6715,Z2700,Z2700⟩,⟨Z3531,(R Z7229 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,Z7476,(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z4866 u72 72),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2025 u104 104),(R Z6036 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3009,Z6873,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z238 65),(R Z4028 u72 72),(R Z7763 u110 110),(R u65 Z238 65)⟩,⟨Z1286,(R Z5083 u86 86),Z1286,Z1286⟩,⟨(R u108 Z2286 108),(R Z6228 u82 82),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3194,Z7007,Z3194,Z3194⟩⟩,⟨⟨(R u106 Z495 106),(R Z4346 u87 87),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1490,(R Z5414 u86 86),Z1490,Z1490⟩,⟨(R u49 Z2545 49),Z6559,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R Z7133 u110 110),Z3357,Z3357⟩⟩,⟨⟨Z676,(R (R Z4736 u72 72) u87 87),Z676,Z676⟩,⟨Z1809,Z5779,Z1809,Z1809⟩,⟨Z2768,Z6742,Z2768,Z2768⟩,⟨Z3579,(R (R Z7253 u82 82) u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,Z7622,(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4898 u72 72) u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u40 (R Z2053 u38 38) 40),Z6097,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u127 Z3057 127),Z6900,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4084,Z7840,(R u15 Z302 15)⟩,⟨Z1341,Z5137,Z1341,Z1341⟩,⟨Z2351,Z6308,Z2351,Z2351⟩,⟨Z3225,(R Z7038 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z531 15),(R Z4408 u26 26),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1532,(R (R Z5506 u87 87) u120 120),Z1532,Z1532⟩,⟨(R u49 Z2596 49),Z6599,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3432,Z7172,Z3432,Z3432⟩⟩,⟨⟨Z705,(R Z4763 u72 72),Z705,Z705⟩,⟨(R u40 Z1831 40),Z5833,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6762 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3637,(R Z7282 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z7659,Z139⟩,⟨Z1084,(R Z4948 u86 86),Z1084,Z1084⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6147,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z3096 u44 44),Z6930,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),Z4172,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1393 u95 95),Z5188,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2454,Z6428,Z2454,Z2454⟩,⟨(R u127 Z3254 127),Z7067,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z582,Z4498,Z582,Z582⟩,⟨Z1659,(R Z5580 u26 26),Z1659,Z1659⟩,⟨Z2655,Z6672,Z2655,Z2655⟩,⟨Z3488,(R (R Z7198 u82 82) u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4799 u26 26) u72 72) u87 87),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1892 u38 38),(R Z5869 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),Z6808,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3690,Z7341,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3747,Z7441,(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R (R Z4835 u72 72) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5992,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2992,Z6840,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z3988 u72 72) u86 86),Z7720,(R u1 Z201 1)⟩,⟨(R Z1259 u26 26),Z5043,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6200 u82 82),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3154 127),Z6979,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z470,(R (R Z4302 u86 86) u120 120),Z470,Z470⟩,⟨Z1447,(R (R Z5379 u86 86) u120 120),Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z6523,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,Z7117,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z634 15),(R Z4698 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1782,(R Z5702 u120 120),Z1782,Z1782⟩,⟨(R u49 Z2717 49),Z6720,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3538,(R Z7235 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,Z7486,(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z4879 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z2035 40),Z6056,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3018,Z6881,Z3018,Z3018⟩⟩,⟨⟨Z250,(R (R Z4038 u72 72) u120 120),Z7767,Z250⟩,⟨Z1318,(R Z5098 u87 87),Z1318,Z1318⟩,⟨Z2300,Z6244,Z2300,Z2300⟩,⟨Z3198,Z7015,Z3198,Z3198⟩⟩,⟨⟨Z499,(R (R Z4357 u87 87) u120 120),Z499,Z499⟩,⟨(R Z1496 u95 95),(R (R Z5427 u26 26) u87 87),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2549 49),Z6567,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,Z7137,Z3376,Z3376⟩⟩,⟨⟨Z688,(R Z4743 u72 72),Z688,Z688⟩,⟨Z1813,(R Z5783 u120 120),Z1813,Z1813⟩,⟨(R Z2778 u38 38),Z6747,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3589,(R Z7257 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3842,Z7633,(R u1 Z100 1)⟩,⟨Z1026,(R (R Z4902 u72 72) u120 120),Z1026,Z1026⟩,⟨(R Z2104 u42 42),(R Z6104 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3068,(R Z6905 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z318 15),Z4118,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1349,(R Z5154 u120 120),Z1349,Z1349⟩,⟨(R (R Z2369 u38 38) u42 42),Z6320,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3229 u110 110),(R Z7043 u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z545 79),Z4422,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1539 96),(R Z5528 u26 26),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 Z2610 49),(R Z6616 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,(R Z7177 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z714,(R Z4767 u72 72),Z714,Z714⟩,⟨Z1847,Z5853,Z1847,Z1847⟩,⟨(R u40 Z2873 40),Z6770,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3644,(R Z7290 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z159,Z3875,(R Z7674 u110 110),Z159⟩,⟨Z1094,(R (R Z4963 u87 87) u120 120),Z1094,Z1094⟩,⟨(R u106 Z2172 106),Z6159,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3108,Z6935,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z421 1),(R Z4180 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1416 u20 20) u26 26) u32 32),Z5192,(R (R (R Z1416 u20 20) u26 26) u32 32),(R (R (R Z1416 u20 20) u26 26) u32 32)⟩,⟨(R u49 Z2509 49),Z6443,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z7073,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z593,Z4510,Z593,Z593⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5584 u26 26) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2670 u20 20),(R Z6695 u110 110),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3495,(R Z7215 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4808 u72 72) u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,Z5882,Z1897,Z1897⟩,⟨(R u113 Z2947 113),Z6817,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3699,Z7360,Z3699,Z3699⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29825 ok29825)
