import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s35339 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342685) (lf 7969840193544191967244) (lf 57349)) (node (lf 8929061900174174208146) (lf 981902377450422358) (lf 107759119401016) (lf 8929061900174174208146)) (node (lf 1089988771729391762) (lf 1135043453861691436) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028021) (lf 76972794044428) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113261375774858) (lf 98966985670672) (lf 8707664924895688933396) (lf 113261375774858)) (node (lf 7010609527555859234970) (lf 1116992771199516688) (lf 8117477227315245695044) (lf 7010609527555859234970)) (node (lf 1810525) (lf 9298140896832749518900) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 115461539381286) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537050976269) (lf 117658683621420) (lf 891810587452260388) (lf 33537050976269)) (node (lf 581699) (lf 783712102706954268) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 927847081992372288) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 945859282216828988) (lf 3187075) (lf 3187075))) (node (node (lf 58827026571307) (lf 981886984287633466) (lf 1098993765584617510) (lf 58827026571307)) (node (lf 51132458688525) (lf 819754091852234796) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399416012) (lf 1080977167783460942) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3359035) (lf 1098999268176199772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 8117477196528920117260) (lf 2483134469)) (node (lf 31339638464533) (lf 85764859985936) (lf 990907372917112888) (lf 31339638464533)) (node (lf 64327672045637) (lf 1135002771931070510) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 891794096455729172) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 119859854393360) (lf 7969840197942238478356) (lf 14161207443)) (node (lf 35738221977645) (lf 112155286896656) (lf 1062957271447568452) (lf 35738221977645)) (node (lf 16980353243) (lf 927841584031531062) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 891806191083634730) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572181645) (lf 918829992434565166) (lf 972880879511109668) (lf 121506572181645)) (node (lf 15302435010) (lf 837755297430192156) (lf 15302435010) (lf 15302435010)) (node (lf 135255904018630) (lf 927853678659469384) (lf 135255904018630) (lf 135255904018630)) (node (lf 3178773) (lf 945863680263340100) (lf 3178773) (lf 3178773))) (node (node (lf 24741897609229) (lf 981891934036115520) (lf 7748479281151949111338) (lf 24741897609229)) (node (lf 121509793849485) (lf 100061195714604) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943791) (lf 1117024657037197396) (lf 16040943791) (lf 16040943791)) (node (lf 3227973) (lf 8707529812508821061644) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13624270987) (lf 3309941) (lf 801722100888141844) (lf 13624270987)) (node (lf 134153036538004) (lf 4832198672) (lf 7748515319844572790844) (lf 134153036538004)) (node (lf 135804116164807) (lf 7084387492795500675124) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943320) (lf 105014769303588) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12147990677) (lf 918823944650850332) (lf 8707754996888236507156) (lf 12147990677)) (node (lf 103916399665309) (lf 1117005965339246608) (lf 9003002010946742485066) (lf 103916399665309)) (node (lf 17181671640) (lf 864793387868880954) (lf 17181671640) (lf 17181671640)) (node (lf 974943) (lf 909832140035276850) (lf 974943) (lf 974943))) (node (node (lf 86441664369572614215221262) (lf 918833290969448500) (lf 1098987168514752548) (lf 86441664369572614215221262)) (node (lf 7047028807) (lf 85767544700956) (lf 7047028807) (lf 7047028807)) (node (lf 7181262891) (lf 136347495596104) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 1098987168514957382) (lf 3260709) (lf 3260709))) (node (node (lf 11142328850567594852390) (lf 131952334995528) (lf 846774590507515954) (lf 11142328850567594852390)) (node (lf 113813078204559) (lf 1080969471201902636) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 111063492976714) (lf 7852679219) (lf 7852679219)) (node (lf 3211601) (lf 972854491231862796) (lf 3211601) (lf 3211601)))) (node (node (node (lf 112710479093899) (lf 3506557) (lf 1098959680723795988) (lf 112710479093899)) (node (lf 66524816023605) (lf 1135002771930857488) (lf 972880880585080892) (lf 66524816023605)) (node (lf 16711885015) (lf 1080962874132201524) (lf 16711885015) (lf 16711885015)) (node (lf 8255332411) (lf 12818645028) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959660571) (lf 98966985670700) (lf 9003074038853966594068) (lf 3959660571)) (node (lf 516151) (lf 1135043453861691408) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 8043744288718243676218) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 108858027065400) (lf 8658067569) (lf 8658067569))) (node (node (lf 1400995) (lf 963877534855512118) (lf 846770192460890150) (lf 1400995)) (node (lf 129207314800843) (lf 1080949679992766492) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792233005) (lf 9298086866831360507980) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457327) (lf 1062964968028889170) (lf 3457327) (lf 3457327))) (node (node (lf 32439284424723) (lf 963883583041880142) (lf 9002983983354093436978) (lf 32439284424723)) (node (lf 7583899665) (lf 1117004865827602476) (lf 7583899665) (lf 7583899665)) (node (lf 68727329415221) (lf 105012756152332) (lf 68727329415221) (lf 68727329415221)) (node (lf 3539287) (lf 8707664920497642422284) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 90119) (lf 3195235) (lf 9002857861673805905932) (lf 90119)) (node (lf 31339638579237) (lf 1135024766928781398) (lf 972886377069330488) (lf 31339638579237)) (node (lf 48933972369429) (lf 819750794525327406) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863540) (lf 1098955282677751820) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1204243) (lf 107215269134352) (lf 891794094777892884) (lf 1204243)) (node (lf 9224227823600260169882) (lf 102260219002896) (lf 7969939303522319876164) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 7084387493895012302902) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 120959097602086) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85835946946058649289785356) (lf 131952334995500) (lf 1098976173398310948) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 7084360458003596869660) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 981890277923520576) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 990895278490615868) (lf 3293443) (lf 3293443))) (node (node (lf 90067113590792198824411146) (lf 1135009371618508858) (lf 1099008059235991590) (lf 90067113590792198824411146)) (node (lf 5167947789) (lf 918833285130780716) (lf 5167947789) (lf 5167947789)) (node (lf 7584211051) (lf 8855401038958056620110) (lf 7584211051) (lf 7584211051)) (node (lf 3522875) (lf 134153237332072) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3342701) (lf 7969939272735994298380) (lf 4630814725)) (node (lf 64325524299813) (lf 85766739034128) (lf 990910671452045368) (lf 64325524299813)) (node (lf 102762974726248130400632900) (lf 981880382318870574) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 945837291984273428) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 136352529055760) (lf 9002857866071852417044) (lf 7748434236364146507923)) (node (lf 68723839311917) (lf 119852807815184) (lf 9002920943954426413126) (lf 68723839311917)) (node (lf 139103053766813) (lf 1080963973643829302) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345000124) (lf 972882534281707562) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990878240020267148) (lf 95668451049518) (lf 1098981670956531748) (lf 990878240020267148)) (node (lf 98531217821735768226848834) (lf 8855274910680699322396) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605860044900) (lf 1080976068271767624) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 107764958167108) (lf 3375389) (lf 3375389))) (node (node (lf 59926403964941) (lf 1116999922857476160) (lf 8707709972986590625834) (lf 59926403964941)) (node (lf 130305886822541) (lf 102259413696556) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855513644349823500462) (lf 9150566962934502342742) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162439) (lf 76969572335628) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7453250302387237781643) (lf 3408249) (lf 891794094777729044) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 117653515894800) (lf 9002893916859104002108) (lf 31339772698647)) (node (lf 1108004270019068054) (lf 9297996781644673400884) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 113643749955258445145505848) (lf 105015977410596) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838921751) (lf 89620667334684) (lf 7969939277134040809492) (lf 5838921751)) (node (lf 139101174472885) (lf 131948912214032) (lf 9002984000946279481426) (lf 139101174472885)) (node (lf 876645) (lf 9298023806540972556346) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 972875382422962226) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 981891933230809140) (lf 115455700910116) (lf 1237135)) (node (lf 57730333745221) (lf 1116978477548503068) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 1117010363385823304) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 990902975072010314) (lf 3211559) (lf 3211559))) (node (node (lf 16040452267) (lf 927853684363739212) (lf 1062947375842525234) (lf 16040452267)) (node (lf 130855776895118) (lf 113254932742188) (lf 130855776895118) (lf 130855776895118)) (node (lf 16577896691) (lf 129755190755423) (lf 16577896691) (lf 16577896691)) (node (lf 3342673) (lf 6936741460621285212172) (lf 3342673) (lf 3342673)))) (node (node (node (lf 112160656171146) (lf 3408255) (lf 7231889370199221420052) (lf 112160656171146)) (node (lf 1531963) (lf 918833285130780688) (lf 8707854098070271393852) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 8855355988668131672116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 134153237332004) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 100060054863916) (lf 93462246801444) (lf 10537361547)) (node (lf 1564855) (lf 864776894657429532) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 927847081589669952) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 118753631862840) (lf 8657969217) (lf 8657969217))) (node (node (lf 10773348923200854310916) (lf 1135007172595253302) (lf 1098976173398310950) (lf 10773348923200854310916)) (node (lf 8634004080183119200394) (lf 8855401011470265925660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630434348) (lf 1117004865827668044) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3195187) (lf 990910678095855704) (lf 3195187) (lf 3195187))) (node (node (lf 92487031301390908245950482) (lf 1117005970372755534) (lf 882808885621522488) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 1135020364117164076) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 882782499154460684) (lf 66528305913909) (lf 66528305913909)) (node (lf 3277145) (lf 891789696731381772) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 8117450174931155845132) (lf 77978150488493595035746308)) (node (lf 33538661834773) (lf 1117012567442522202) (lf 1098987168514752568) (lf 33538661834773)) (node (lf 64327135158341) (lf 8855274920576303972398) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 860280997248581652) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 112163272884240) (lf 990873288056438804) (lf 3422740499)) (node (lf 35738222026781) (lf 918839882200645648) (lf 9002956971651933814852) (lf 35738222026781)) (node (lf 51132995575837) (lf 9150422830154240180278) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067180253) (lf 134153237332006) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663780156267462668) (lf 138549404860460) (lf 115454224302116) (lf 85837127663780156267462668)) (node (lf 46734412161093) (lf 9150395794262824747036) (lf 46734412161093) (lf 46734412161093)) (node (lf 134156258156740) (lf 8043744292016778559552) (lf 134156258156740) (lf 134156258156740)) (node (lf 3244301) (lf 1062952873400983612) (lf 3244301) (lf 3244301))) (node (node (lf 102816082649227) (lf 918839888039215168) (lf 9002812842170206535722) (lf 102816082649227)) (node (lf 59929625468997) (lf 1080962874132037676) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960527) (lf 9150666037728258162766) (lf 7449960527) (lf 7449960527)) (node (lf 3408193) (lf 666609713080860684) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2885787659) (lf 3441009) (lf 8707836057283482812428) (lf 2885787659)) (node (lf 103915996995733) (lf 981870486713761808) (lf 120953259130936) (lf 103915996995733)) (node (lf 103367511432038939215151174) (lf 9150666020136072118318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440393833) (lf 990873288258060308) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182836931262867980292) (lf 783715955829489692) (lf 7969876226739257507860) (lf 10182836931262867980292)) (node (lf 68723570810909) (lf 927853678659469328) (lf 972886378143219782) (lf 68723570810909)) (node (lf 139103053652125) (lf 7896125297933001785398) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056891) (lf 105014769811498) (lf 1056891) (lf 1056891))) (node (node (lf 270363) (lf 1080959579020197934) (lf 990899676335603748) (lf 270363)) (node (lf 1035945575865442498) (lf 7600923335263932383260) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196226605860028488) (lf 963883575726948424) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522845) (lf 1098986074036666436) (lf 3522845) (lf 3522845))) (node (node (lf 59927477723149) (lf 112163272884296) (lf 882798992432857130) (lf 59927477723149)) (node (lf 1062962225558880396) (lf 1080966172666970156) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194665) (lf 9150666044325327929434) (lf 7584194665) (lf 7584194665)) (node (lf 3342663) (lf 945832893064970252) (lf 3342663) (lf 3342663)))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 81370840072212) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 138546786959376) (lf 7969903270327254335548) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 8855301945472603127860) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754200477940) (lf 111063492804644) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12282159251) (lf 981891931620196380) (lf 9002956945263654748180) (lf 12282159251)) (node (lf 1135012671898730676) (lf 1080981565829988368) (lf 1098993765584797778) (lf 1135012671898730676)) (node (lf 942187) (lf 963872580610621498) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 1062954527366152242) (lf 2056431) (lf 2056431))) (node (node (lf 2214830097) (lf 1135014320561684532) (lf 1098997064119549988) (lf 2214830097)) (node (lf 99740291233317385855918146) (lf 8043699236229295472668) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250155) (lf 1135026961187029064) (lf 16846250155) (lf 16846250155)) (node (lf 3195179) (lf 1062960569982378058) (lf 3195179) (lf 3195179))) (node (node (lf 1974447) (lf 963882483530252364) (lf 9002857882564526833714) (lf 1974447)) (node (lf 7583948877) (lf 131948912115756) (lf 7583948877) (lf 7583948877)) (node (lf 16577880275) (lf 105012755988492) (lf 16577880275) (lf 16577880275)) (node (lf 3277139) (lf 7748398199865981878284) (lf 3277139) (lf 3277139)))) (node (node (node (lf 3154255887) (lf 10939293712) (lf 9002776801278559600660) (lf 3154255887)) (node (lf 94902964506261946789871642) (lf 981883680853491728) (lf 9003074060844199149628) (lf 94902964506261946789871642)) (node (lf 121510733439131) (lf 9150512901047276126260) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 105015306240038) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 107215269134380) (lf 945849385739436068) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 85767544471580) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 1080969471201968192) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 129755190755384) (lf 17249050817) (lf 17249050817))) (node (node (lf 56628540203047) (lf 102265520717882) (lf 129749620293670) (lf 56628540203047)) (node (lf 5167996997) (lf 9298275991627431346204) (lf 5167996997) (lf 5167996997)) (node (lf 132507057873101) (lf 9150548943038434689100) (lf 132507057873101) (lf 132507057873101)) (node (lf 3326259) (lf 1062968272133914712) (lf 3326259) (lf 3326259))) (node (node (lf 133602945179827) (lf 119857706909780) (lf 103361072824376) (lf 133602945179827)) (node (lf 102157552558725185994768402) (lf 136347495596076) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389300) (lf 909804096918732812) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3391835) (lf 990868890009927692) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335443) (lf 3260777) (lf 891789699013197836) (lf 1335443)) (node (lf 64324987412501) (lf 1117024662070427760) (lf 111057654333496) (lf 64324987412501)) (node (lf 64327672078421) (lf 927837185985019950) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986667575) (lf 860290892853379092) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 13086916624) (lf 7231970434992514236436) (lf 10403094675)) (node (lf 68723570860085) (lf 981890277923356688) (lf 9002983993249698086980) (lf 68723570860085)) (node (lf 12839352759550854397980) (lf 864791189650931766) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 141304224719069) (lf 93464864161834) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 837765199141748782) (lf 134148203675684) (lf 121506572230805)) (node (lf 97926681079912863791333380) (lf 819740899725983772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 8855419045659984740416) (lf 7986798631) (lf 7986798631)) (node (lf 3375377) (lf 891820484734795844) (lf 3375377) (lf 3375377))) (node (node (lf 1053937981793255562) (lf 105564055699520) (lf 93465468141610) (lf 1053937981793255562)) (node (lf 121509793849541) (lf 864791188308672556) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 1135024762163740756) (lf 16175194343) (lf 16175194343)) (node (lf 3522881) (lf 7231790286609372577804) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10403029131) (lf 3539313) (lf 1062926485121990668) (lf 10403029131)) (node (lf 103366241173652) (lf 95660598984720) (lf 134148204068920) (lf 103366241173652)) (node (lf 135804250415315) (lf 819754093060210740) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077753) (lf 1062930883168428052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981059645553156100) (lf 837759151358033948) (lf 9002893894868871446548) (lf 10182981059645553156100)) (node (lf 95509714816837451367415836) (lf 1135019264605519888) (lf 9003074066341757288518) (lf 95509714816837451367415836)) (node (lf 778319) (lf 8043744286519220420662) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 1098971775352168490) (lf 1007735) (lf 1007735))) (node (node (lf 778267) (lf 1135014320159031342) (lf 945864778902454308) (lf 778267)) (node (lf 4899528773) (lf 9150449837458353291292) (lf 4899528773) (lf 4899528773)) (node (lf 7315742795) (lf 1135020364117164104) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 972886377539240006) (lf 3522847) (lf 3522847))) (node (node (lf 11068532865973856010252) (lf 13086916680) (lf 8707836073776157229098) (lf 11068532865973856010252)) (node (lf 1695823) (lf 918839882200645676) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 105012756471820) (lf 17248952557) (lf 17248952557)) (node (lf 3260747) (lf 1098955282677268492) (lf 3260747) (lf 3260747)))) (node (node (node (lf 42334217805837) (lf 3391869) (lf 846758097832951828) (lf 42334217805837)) (node (lf 135252682399894) (lf 95663149137936) (lf 9002920938456868274236) (lf 135252682399894)) (node (lf 12691900403601495457864) (lf 927840484519903284) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140754200461528) (lf 118760074313764) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1777815) (lf 1116999920441557020) (lf 990873288862040084) (lf 1777815)) (node (lf 1135012671898681500) (lf 1117012562409111568) (lf 9003074076237361938520) (lf 1135012671898681500)) (node (lf 1892581) (lf 9298077849736501100602) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 1098976173398679602) (lf 1958079) (lf 1958079))) (node (node (lf 303139) (lf 100066497462326) (lf 134148204068900) (lf 303139)) (node (lf 99740291233317385788735498) (lf 927827290783072284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930637) (lf 927853679062138956) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391789) (lf 972892974609006674) (lf 3391789) (lf 3391789))) (node (node (lf 32439284441139) (lf 1117004870861127756) (lf 9002920932959310135346) (lf 32439284441139)) (node (lf 7583948817) (lf 112155823800364) (lf 7583948817) (lf 7583948817)) (node (lf 16309182643) (lf 860280996711710732) (lf 16309182643) (lf 16309182643)) (node (lf 3539285) (lf 9002776796880513089548) (lf 3539285) (lf 3539285)))) (node (node (node (lf 5301985295) (lf 89620666875920) (lf 7748434233061047418900) (lf 5301985295)) (node (lf 138001394393267) (lf 864791188308672528) (lf 891820485338775620) (lf 138001394393267)) (node (lf 990912328639266970) (lf 1135006070466052148) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727329366109) (lf 107758515421222) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 112163272884268) (lf 1098971775351734308) (lf 8043618171440365453450)) (node (lf 17248559293) (lf 1116978477548273692) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 918839882737614912) (lf 7852597349) (lf 7852597349)) (node (lf 2105585) (lf 882810542942093372) (lf 2105585) (lf 2105585))) (node (node (lf 10847144907794593103878) (lf 927843788759089210) (lf 945863679390810150) (lf 10847144907794593103878)) (node (lf 51132458688581) (lf 864786790262095916) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127590605) (lf 9298239989218691383372) (lf 139104127590605) (lf 139104127590605)) (node (lf 3522871) (lf 120959097700444) (lf 3522871) (lf 3522871))) (node (node (lf 133603213598867) (lf 131954482479188) (lf 909834881834975288) (lf 133603213598867)) (node (lf 133605361377491) (lf 1080983764853276716) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187076642734132) (lf 972854491702034444) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3178845) (lf 7231970430594467725324) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 8117414146134136815628) (lf 90117)) (node (lf 8929061901273685835922) (lf 981902379597906006) (lf 1062957271447273528) (lf 8929061901273685835922)) (node (lf 1089990970752647314) (lf 810743596075876398) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664461493) (lf 1062954524816015372) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1140973581) (lf 100066497314832) (lf 9002812830075578630164) (lf 1140973581)) (node (lf 9224227824150620029098) (lf 1135007169977434128) (lf 909834883848290372) (lf 9224227824150620029098)) (node (lf 51133398294605) (lf 9150666023434607001652) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419772) (lf 115455096930342) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237020685) (lf 117660831105068) (lf 972875381952888868) (lf 51129237020685)) (node (lf 614467) (lf 8855220867485170778140) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 7896134310629814681664) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 972882535489667132) (lf 3219847) (lf 3219847))) (node (node (lf 58827831877675) (lf 981891933633462330) (lf 1062968266563715110) (lf 58827831877675)) (node (lf 59928551710733) (lf 837768490630152236) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598604) (lf 1117005965339295822) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3391803) (lf 1098999263142862940) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 909804097522712588) (lf 4630618117)) (node (lf 64325255864357) (lf 783712100156669968) (lf 115455700910136) (lf 64325255864357)) (node (lf 51132995510293) (lf 918829987132964910) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 909832138022010900) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 131952334995472) (lf 8117414150532183326740) (lf 12013756563)) (node (lf 35738221977629) (lf 113254932742160) (lf 1098986069003403332) (lf 35738221977629)) (node (lf 14832853149) (lf 100061195862070) (lf 14832853149) (lf 14832853149)) (node (lf 139104127525053) (lf 909820589593149482) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730837) (lf 918841538044854318) (lf 990895278289027108) (lf 121508719730837)) (node (lf 125358017388738) (lf 7527109337371195686940) (lf 125358017388738) (lf 125358017388738)) (node (lf 66527500755017) (lf 112155823800392) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277077) (lf 972885284470063172) (lf 3277077) (lf 3277077))) (node (node (lf 59926403964965) (lf 1080969474624847936) (lf 7969840210036866383914) (lf 59926403964965)) (node (lf 130305886871693) (lf 1080963973643681836) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 1135039055815114836) (lf 16040911055) (lf 16040911055)) (node (lf 3260741) (lf 9002677717688710758412) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11476885643) (lf 3342709) (lf 81367618846740) (lf 11476885643)) (node (lf 1499191) (lf 112155286667280) (lf 7969876248729490063420) (lf 1499191)) (node (lf 118211661586583) (lf 837768492375031860) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 93464864047140) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 98966516703378) (lf 918841536836894748) (lf 9002902902068126203924) (lf 98966516703378)) (node (lf 139100906021045) (lf 1135020364117164048) (lf 9003074068540780544074) (lf 139100906021045)) (node (lf 2097372) (lf 7527136375461634375738) (lf 2097372) (lf 2097372)) (node (lf 909407) (lf 909824987639660594) (lf 909407) (lf 909407))) (node (node (lf 1269911) (lf 927840490224205876) (lf 1098989367538040868) (lf 1269911)) (node (lf 57730333745223) (lf 963856087936204828) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 138546787287112) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 945866978798223434) (lf 3309861) (lf 3309861))) (node (node (lf 11142328850567594852366) (lf 136352529055816) (lf 882803388063350834) (lf 11142328850567594852366)) (node (lf 131405532684431) (lf 1116998268757737516) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896947) (lf 115461539487826) (lf 7986896947) (lf 7986896947)) (node (lf 3244369) (lf 1062926485121449996) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10470137994) (lf 3539325) (lf 6567806583544469602324) (lf 10470137994)) (node (lf 1405158271937331252) (lf 819754091852234768) (lf 8707836083671761879100) (lf 1405158271937331252)) (node (lf 2040025) (lf 1116991671688036404) (lf 2040025) (lf 2040025)) (node (lf 8255135803) (lf 6980100132) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 98960543219756) (lf 93461307244580) (lf 6107144219)) (node (lf 516143) (lf 810733698323677212) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 8855419042361449857082) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 111063492804664) (lf 8658067521) (lf 8658067521))) (node (node (lf 1466531) (lf 981891933365026870) (lf 882798990016725030) (lf 1466531)) (node (lf 120410416439435) (lf 1116978477548601372) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016824881924623630630988) (lf 963882476215369804) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506479) (lf 1098993765584617535) (lf 3506479) (lf 3506479))) (node (node (lf 63225878470707) (lf 981897979403911246) (lf 9003001997752602951730) (lf 63225878470707)) (node (lf 1513271052682756168) (lf 1135019264605519916) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 68727597867109) (lf 860290892316508172) (lf 68727597867109) (lf 68727597867109)) (node (lf 3178841) (lf 9002812825677532119052) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155655) (lf 3228003) (lf 7305793435686459179020) (lf 155655)) (node (lf 31339638579221) (lf 1080983768276009050) (lf 990900775847247928) (lf 31339638579221)) (node (lf 51132995625029) (lf 819750795330633774) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117027414004498612) (lf 105013292859412) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1543675923) (lf 10939334672) (lf 909808493555810324) (lf 1543675923)) (node (lf 1548349) (lf 1080966172666970128) (lf 8117513256112264724548) (lf 1548349)) (node (lf 51133398229021) (lf 7527109351664846848054) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792886373586534460) (lf 12818645030) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127537679366701088780) (lf 131954482479148) (lf 103358120001572) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 810733699665920028) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1080969471202066496) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 105015977771068) (lf 3318163) (lf 3318163))) (node (node (lf 90068884478223274941366282) (lf 1135014320964337722) (lf 801734195918815274) (lf 90068884478223274941366282)) (node (lf 7315628109) (lf 927840484519739436) (lf 7315628109) (lf 7315628109)) (node (lf 7584211047) (lf 9150548944137946316878) (lf 7584211047) (lf 7584211047)) (node (lf 3277117) (lf 134148204068959) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 945832894541742092) (lf 2617434119)) (node (lf 64325524299797) (lf 918820090991050768) (lf 118754235842616) (lf 64325524299797)) (node (lf 102762974726248130400632852) (lf 1080959575597416494) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577650871) (lf 972882532805312532) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 138549404860432) (lf 7305793440084505690132) (lf 1220629)) (node (lf 68723839311901) (lf 131948912115728) (lf 7969939304621831503942) (lf 68723839311901)) (node (lf 16980353229) (lf 1116992771199664182) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513899808129212) (lf 972870984376451114) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873428) (lf 107214061338670) (lf 891820483057057828) (lf 990895282651873428)) (node (lf 98531217785703672605851654) (lf 9297996768450533867548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040712) (lf 1117004865827602504) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391773) (lf 107759119622212) (lf 3391773) (lf 3391773))) (node (node (lf 33538124849165) (lf 1135012670153392192) (lf 9002857878166480322602) (lf 33538124849165)) (node (lf 130306960629901) (lf 918836583665713196) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974385) (lf 9298140915524447191126) (lf 1974385) (lf 1974385)) (node (lf 3211591) (lf 846753699786424332) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155085) (lf 3424633) (lf 945837291111481364) (lf 1155085)) (node (lf 30239992635415) (lf 119852807585808) (lf 7969885255928744820796) (lf 30239992635415)) (node (lf 1108004270018969750) (lf 864790089333997620) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 113643749955257345633878072) (lf 107764957872164) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1237139) (lf 107212853379100) (lf 8117513229723985657876) (lf 1237139)) (node (lf 139101174472861) (lf 136347495596048) (lf 990907373722501202) (lf 139101174472861)) (node (lf 942181) (lf 918836583665827898) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 990896933328093234) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 1080962877555081268) (lf 1098993765584617508) (lf 1564823)) (node (lf 7047159881) (lf 1134992876326420508) (lf 7047159881) (lf 7047159881)) (node (lf 16040943819) (lf 1135024762163740744) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 111063493050442) (lf 3309863) (lf 3309863))) (node (node (lf 131403384971407) (lf 927853686511222860) (lf 1098976173398360114) (lf 131403384971407)) (node (lf 130855776862350) (lf 5637734444) (lf 130855776862350) (lf 130855776862350)) (node (lf 16846332147) (lf 134153237332063) (lf 16846332147) (lf 16846332147)) (node (lf 3162451) (lf 7231889365801174908940) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13691486349) (lf 3441023) (lf 7305676346494193844244) (lf 13691486349)) (node (lf 33539064487979) (lf 927840484519739408) (lf 9003002003250161090620) (lf 33539064487979)) (node (lf 104576584825608357357895706) (lf 9150503893848021368884) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 134148203995172) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 102265520603180) (lf 846770192460890148) (lf 12550643867)) (node (lf 1564847) (lf 85766739165212) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 105558754000960) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 120959097602104) (lf 17249050873) (lf 17249050873))) (node (node (lf 10773348927598900822020) (lf 1135014320695902262) (lf 103358120001574) (lf 10773348927598900822020)) (node (lf 8634058123378647646346) (lf 8855419025868775440412) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824868412175078228012) (lf 1135019264605585484) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3227955) (lf 990910671653404760) (lf 3227955) (lf 3227955))) (node (node (lf 92487031319405306755432466) (lf 1135020366734786638) (lf 909830483788398648) (lf 92487031319405306755432466)) (node (lf 50033618231379) (lf 117653516222508) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329300533) (lf 891817738975625228) (lf 68727329300533) (lf 68727329300533)) (node (lf 3293529) (lf 909804095509299212) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 882782499758440460) (lf 1204363)) (node (lf 64325524299827) (lf 1135026963804553306) (lf 945866977925742648) (lf 64325524299827)) (node (lf 46734814781461) (lf 864786790799114286) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 765693306889125908) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422773267) (lf 113260637044752) (lf 81370840236052) (lf 3422773267)) (node (lf 68723839311931) (lf 927847081589604368) (lf 8117540277710028996676) (lf 68723839311931)) (node (lf 68725718556701) (lf 9297996782744185028662) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 860285396771553322) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736230924) (lf 138551552344108) (lf 118753161838628) (lf 85837127663781805736230924)) (node (lf 55531042086981) (lf 9297969746852769595420) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 8855401031261475225664) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 1098983325056270396) (lf 3260685) (lf 3260685))) (node (node (lf 129205167055019) (lf 918841539252813888) (lf 846770192461004842) (lf 129205167055019)) (node (lf 51132458639373) (lf 1116991671687872556) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 9298239990318203011150) (lf 7449927759) (lf 7449927759)) (node (lf 3440961) (lf 6272559594774731063308) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033271307) (lf 3457393) (lf 9002983962463372509196) (lf 5033271307)) (node (lf 134702859460787) (lf 1080949679992307728) (lf 1062970465587003448) (lf 134702859460787)) (node (lf 103367511432038939215151126) (lf 9298239972726016966702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295513) (lf 105013293416468) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182981059645553156114) (lf 810737553593761820) (lf 8117450179329202356244) (lf 10182981059645553156114)) (node (lf 68723570745373) (lf 112155823800336) (lf 9002983994349209714758) (lf 68723570745373)) (node (lf 1135028616763637916) (lf 7896134305132256542774) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056887) (lf 93465468461098) (lf 1056887) (lf 1056887))) (node (node (lf 778273) (lf 1116988376039227438) (lf 107759119400996) (lf 778273)) (node (lf 117661570228418) (lf 864776895999770652) (lf 117661570228418) (lf 117661570228418)) (node (lf 1925227) (lf 981897974504865864) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 1098986069003329604) (lf 3359007) (lf 3359007))) (node (node (lf 11068316684945203691532) (lf 113260637044808) (lf 8707746001783609655338) (lf 11068316684945203691532)) (node (lf 1062970472097464460) (lf 1116994970222805036) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8657969257) (lf 9298239996915272777818) (lf 8657969257) (lf 8657969257)) (node (lf 3162443) (lf 972854491231846412) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 1062930883167944724) (lf 42333143965709)) (node (lf 104465887019158) (lf 837765192095219728) (lf 8117477222917199183932) (lf 104465887019158)) (node (lf 66526426882133) (lf 9150449850652492824628) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284696) (lf 111057050353700) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14429905047) (lf 1080953531236483100) (lf 972858890352525332) (lf 14429905047)) (node (lf 9298023808194401697948) (lf 1117010363385823248) (lf 9003074072938827055186) (lf 9298023808194401697948)) (node (lf 942147) (lf 1080966172667084858) (lf 942147) (lf 942147)) (node (lf 2056383) (lf 1062947375842844722) (lf 2056383) (lf 2056383))) (node (node (lf 4362346525) (lf 837769597188259894) (lf 120953259130916) (lf 4362346525)) (node (lf 99739700883462732043010058) (lf 8855355975473992138780) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 1117024657037197384) (lf 15772246187) (lf 15772246187)) (node (lf 3244331) (lf 1098989372571549770) (lf 3244331) (lf 3244331))) (node (node (lf 1974465) (lf 981896882039767116) (lf 7748515314347014651954) (lf 1974465)) (node (lf 5302231057) (lf 136347495497772) (lf 5302231057) (lf 5302231057)) (node (lf 16577880243) (lf 76972189581324) (lf 16577880243) (lf 16577880243)) (node (lf 3293523) (lf 7969759128750899150860) (lf 3293523) (lf 3293523)))) (node (node (node (lf 5301739535) (lf 10939293740) (lf 801722101290909716) (lf 5301739535)) (node (lf 94905178124558541550665754) (lf 1080962874132037648) (lf 7748524331441874059332) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 981883680853753908) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 12818251814) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 10939334700) (lf 972870983906312228) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 963856087935975452) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8929278100447367282850) (lf 1116998268757803072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 129749620613176) (lf 17249018097) (lf 17249018097))) (node (node (lf 56628003266567) (lf 107214866546746) (lf 990895278289027110) (lf 56628003266567)) (node (lf 6241755211) (lf 810743593928343596) (lf 6241755211) (lf 6241755211)) (node (lf 139104396091621) (lf 9298122895628379537484) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424565) (lf 1062968266563772504) (lf 3424565) (lf 3424565))) (node (node (lf 102816485367955) (lf 119859854393428) (lf 1062952873400696888) (lf 102816485367955)) (node (lf 102158438002440724053245970) (lf 138546787287084) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582258228) (lf 945860934504169484) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3440987) (lf 76972793724940) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597587) (lf 3309929) (lf 8707754992490189996044) (lf 1597587)) (node (lf 33538930286629) (lf 1135039058432458864) (lf 1062960569982206008) (lf 33538930286629)) (node (lf 64327403610181) (lf 95663149350958) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130803) (lf 882810540257738772) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 117658683621392) (lf 7305757411287486660628) (lf 12013707411)) (node (lf 33539064438813) (lf 1080969471201902608) (lf 990899677141106756) (lf 33539064438813)) (node (lf 12839492372788972978204) (lf 8855301946572114755638) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 141304224653533) (lf 860290894329774122) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914386186381) (lf 864786796906020910) (lf 882808885621522468) (lf 103914386186381)) (node (lf 97926681115941660810297348) (lf 7896026204447548293148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 9150666030031676768320) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 909834889686761540) (lf 3408145) (lf 3408145))) (node (node (lf 1053944578863022218) (lf 107215269298240) (lf 1062942977796014122) (lf 1053944578863022218)) (node (lf 130305886871749) (lf 100060390408236) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194319) (lf 1080983764853276756) (lf 16175194319) (lf 16175194319)) (node (lf 3547567) (lf 7748299120674179547148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476770955) (lf 3178869) (lf 1098955282677825548) (lf 11476770955)) (node (lf 134153036538034) (lf 100059182366736) (lf 1099008059235991608) (lf 134153036538034)) (node (lf 119311441748119) (lf 819754093865517108) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305946681) (lf 1098983322371915796) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537312403) (lf 864780749122306076) (lf 7748524305053594992660) (lf 10537312403)) (node (lf 106115557187765) (lf 113255335444496) (lf 945866979402203210) (lf 106115557187765)) (node (lf 17248788697) (lf 8855401025763917086774) (lf 17248788697) (lf 17248788697)) (node (lf 1007727) (lf 860290894866645042) (lf 1007727) (lf 1007727))) (node (node (lf 778263) (lf 819754099167117364) (lf 990900775847247908) (lf 778263)) (node (lf 48933166964805) (lf 9298023790048298139676) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742763) (lf 117653516222536) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 990900776048754758) (lf 3178789) (lf 3178789))) (node (node (lf 1433647) (lf 117660831105096) (lf 9003001993354556440618) (lf 1433647)) (node (lf 5302214727) (lf 927847081589604396) (lf 5302214727) (lf 5302214727)) (node (lf 140753663541484) (lf 105015306608690) (lf 140753663541484) (lf 140753663541484)) (node (lf 3293515) (lf 765688905285812236) (lf 3293515) (lf 3293515)))) (node (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 882786895388786708) (lf 80999653353768227677749252)) (node (lf 35737953558581) (lf 963865983540641808) (lf 8117513251714218213436) (lf 35737953558581)) (node (lf 1549304248486510664) (lf 98961684234292) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2056315) (lf 118753631862820) (lf 2056315) (lf 2056315))) (node (node (lf 1777813) (lf 1134996726765027356) (lf 8707854076080038838292) (lf 1777813)) (node (lf 1564735) (lf 1135026961187029008) (lf 9003074078436385194076) (lf 1564735)) (node (lf 1925349) (lf 8855364999165921312826) (lf 1925349) (lf 1925349)) (node (lf 1153058960071049406) (lf 105015977410616) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 319523) (lf 918841538581725238) (lf 1099008059235991588) (lf 319523)) (node (lf 120410416455883) (lf 7896134290838605381660) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930605) (lf 7896134317226884448332) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457325) (lf 990907373118521426) (lf 3457325) (lf 3457325))) (node (node (lf 30240126951443) (lf 1135019267223158860) (lf 8117513246216660074546) (lf 30240126951443)) (node (lf 7583932489) (lf 963882476215304236) (lf 7583932489) (lf 7583932489)) (node (lf 2007157) (lf 765688908842614796) (lf 2007157) (lf 2007157)) (node (lf 3408215) (lf 801717703244398604) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11745222795) (lf 107212852920336) (lf 7969795161945964691476) (lf 11745222795)) (node (lf 103916399583387) (lf 100060390408208) (lf 9002902928456405270596) (lf 103916399583387)) (node (lf 1126020867820241050) (lf 8855401024664405458996) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727329366077) (lf 108864469516326) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 113260637044780) (lf 97860293378084) (lf 1286173)) (node (lf 140750441922748) (lf 1134992876326191132) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 7896125303430559924288) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 882808887433527356) (lf 17248952513) (lf 17248952513))) (node (node (lf 10847144912192639614982) (lf 927848738104918074) (lf 1098986069003108390) (lf 10847144912192639614982)) (node (lf 59928551710789) (lf 95662343831596) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167116) (lf 9298276018015710412876) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3211577) (lf 120953259155548) (lf 3211577) (lf 3211577))) (node (node (lf 6863008549520194945170) (lf 136352529055828) (lf 945863679390810168) (lf 6863008549520194945170)) (node (lf 120410953375891) (lf 1117012562409111596) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 990896930777956364) (lf 139104933028083) (lf 139104933028083)) (node (lf 3244381) (lf 7305757406889440149516) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 846753702739410956) (lf 155653)) (node (lf 1482805) (lf 1080981571400237142) (lf 1098986069003108408) (lf 1482805)) (node (lf 48933972369477) (lf 9150395804158429397038) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982863588) (lf 1062926485121916940) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 2214731789) (lf 102265520603152) (lf 846758097833099284) (lf 2214731789)) (node (lf 9224227824150620029082) (lf 102259413696528) (lf 8707773037675025088580) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 9298239976024551850036) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 118760074313766) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569877) (lf 119857706909740) (lf 97863514603556) (lf 51131384569877)) (node (lf 680003) (lf 6715425576528734748700) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 8855365002464456196160) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 972880879981101116) (lf 3252619) (lf 3252619))) (node (node (lf 32438747488267) (lf 1080966176089964602) (lf 1098999263142838310) (lf 32438747488267)) (node (lf 6241755205) (lf 864790088797028396) (lf 6241755205) (lf 6241755205)) (node (lf 1135039063399366860) (lf 1135020364117213262) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3473723) (lf 129755190755432) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 3260781) (lf 8707773006888699510796) (lf 2483200005)) (node (lf 64325255864341) (lf 810733698323546128) (lf 1062964968028782648) (lf 64325255864341)) (node (lf 64327672045589) (lf 927837186387722286) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 909808494965243924) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 131954482479120) (lf 846758100785922068) (lf 14161240211)) (node (lf 68723839311925) (lf 5637734416) (lf 9003074065242245660740) (lf 68723839311925)) (node (lf 139103053766861) (lf 963870381587365942) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513900345131228) (lf 945860936517435434) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730829) (lf 927837191689322542) (lf 103361072824356) (lf 121508719730829)) (node (lf 1630279) (lf 7600896313666168111132) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 963882476215304264) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293461) (lf 972885278027612228) (lf 3293461) (lf 3293461))) (node (node (lf 33538124898317) (lf 1080971125838446656) (lf 8117414162626811232298) (lf 33538124898317)) (node (lf 130306960629957) (lf 1116992771199516716) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 1135043453861691476) (lf 16040911023) (lf 16040911023)) (node (lf 3293509) (lf 765688905285795852) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13624369291) (lf 3252619) (lf 846758097832935444) (lf 13624369291)) (node (lf 31339772796967) (lf 113254932512784) (lf 882808888037507132) (lf 31339772796967)) (node (lf 1108004270019068102) (lf 8855274923874838855732) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 113643749955258445950812216) (lf 105015306240036) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 927831143905607708) (lf 7748542319452104507412) (lf 1237015)) (node (lf 139100906021021) (lf 117653516222480) (lf 8117540285406610391122) (lf 139100906021021)) (node (lf 2097368) (lf 864793388674187322) (lf 2097368) (lf 2097368)) (node (lf 115457138689183988937637950) (lf 945860937054306354) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 107214463991860) (lf 972892974139195428) (lf 1269903)) (node (lf 5973286981) (lf 981870486714122268) (lf 5973286981) (lf 5973286981)) (node (lf 16846266603) (lf 981902372551442504) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 972888583004946506) (lf 3326245) (lf 3326245))) (node (node (lf 11142328850567594819598) (lf 138549404860488) (lf 972875381952938034) (lf 11142328850567594819598)) (node (lf 130855776895174) (lf 1135012667535654956) (lf 130855776895174) (lf 130855776895174)) (node (lf 8255332403) (lf 118760074371160) (lf 8255332403) (lf 8255332403)) (node (lf 3260753) (lf 6567806579146423091212) (lf 3260753) (lf 3260753)))) (node (node (node (lf 112160656171146) (lf 3359103) (lf 765693304271880212) (lf 112160656171146)) (node (lf 1405189058262908980) (lf 864790088797028368) (lf 9002983988851651575868) (lf 1405189058262908980)) (node (lf 1794139) (lf 1135006070465953844) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 129755190755364) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 107214463729708) (lf 129749620146212) (lf 6107389979)) (node (lf 1581247) (lf 819740897712635932) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 9298239979323086733370) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 115455096930360) (lf 8658034801) (lf 8658034801))) (node (node (lf 10773132750418740527108) (lf 1080963977066709046) (lf 1062942977795899430) (lf 10773132750418740527108)) (node (lf 8634058124478226456770) (lf 1134992876326518812) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630956) (lf 981896874993287244) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522863) (lf 1098993770618060882) (lf 3522863) (lf 3522863))) (node (node (lf 92484965266054652776169490) (lf 981897981551394894) (lf 1098976173398753330) (lf 92484965266054652776169490)) (node (lf 1513252360850833424) (lf 1080977167783411756) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 68727597867093) (lf 846753702135431180) (lf 68727597867093) (lf 68727597867093)) (node (lf 3211609) (lf 846753699786588172) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548871) (lf 3260771) (lf 7453367388276404027404) (lf 548871)) (node (lf 64325255864371) (lf 1080983770423492698) (lf 108858631045176) (lf 64325255864371)) (node (lf 64327672045651) (lf 837765193034842158) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980596) (lf 81370236092436) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422724115) (lf 13086818320) (lf 945837291111645204) (lf 3422724115)) (node (lf 35738222026805) (lf 1135009369000722448) (lf 945863680867319876) (lf 35738222026805)) (node (lf 68725718605853) (lf 837769591886659638) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 129755190755366) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280084) (lf 136350381572140) (lf 107756703383588) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 7527082315773431414812) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1116998268757901376) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 103361073111100) (lf 3350935) (lf 3350935))) (node (node (lf 90068884532266470469812234) (lf 105564055601216) (lf 6936777505910978658346) (lf 90068884532266470469812234)) (node (lf 6241755149) (lf 98961684070444) (lf 6241755149) (lf 6241755149)) (node (lf 7584211023) (lf 9298122896727891165262) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 1099008064269221996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 9002956940865608237068) (lf 4765048839)) (node (lf 64324987297813) (lf 85767544340496) (lf 1062968266563715128) (lf 64324987297813)) (node (lf 1761367) (lf 1135002771931168814) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 972858889748545556) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46731190509573) (lf 138551552344080) (lf 7453367392674450538516) (lf 46731190509573)) (node (lf 33538661785629) (lf 136347495497744) (lf 8117513257211776352326) (lf 33538661785629)) (node (lf 14832738461) (lf 1135007169977581622) (lf 14832738461) (lf 14832738461)) (node (lf 9335178535360133824700) (lf 990896932791222314) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990895282651873420) (lf 963877534318641198) (lf 945863679390810148) (lf 990895282651873420)) (node (lf 98531217821735768159698950) (lf 864776895194464284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757368004680) (lf 1135019264605519944) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473693) (lf 1062957277017636932) (lf 3473693) (lf 3473693))) (node (node (lf 59927477723173) (lf 1135014321366990912) (lf 7305793452179133595690) (lf 59927477723173)) (node (lf 1062970472097464516) (lf 102260219002924) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211049) (lf 9298239994716249522262) (lf 7584211049) (lf 7584211049)) (node (lf 3227975) (lf 882782497342259212) (lf 3227975) (lf 3227975)))) (node (node (node (lf 24740152582155) (lf 3449251) (lf 972858889278357524) (lf 24740152582155)) (node (lf 65424633258023) (lf 131948911886352) (lf 891816087292264508) (lf 65424633258023)) (node (lf 1108003719927611542) (lf 7600923348458071916596) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775554777) (lf 107758515421220) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1499287) (lf 963877533110681628) (lf 945837292588253204) (lf 1499287)) (node (lf 139100905971869) (lf 138546787287056) (lf 9003002015344788996178) (lf 139100905971869)) (node (lf 876647) (lf 927843783054786618) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 105015306682418) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 1135006073083625524) (lf 118754235842596) (lf 1564815)) (node (lf 1663051) (lf 918820091528314908) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1080983764853276744) (lf 16040943787) (lf 16040943787)) (node (lf 3326247) (lf 111057654505546) (lf 3326247) (lf 3326247))) (node (node (lf 1071961176664260750) (lf 112161125466188) (lf 8117414167024857743410) (lf 1071961176664260750)) (node (lf 1071970524325265550) (lf 117653516124204) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443662547) (lf 860268902083624972) (lf 16443662547) (lf 16443662547)) (node (lf 3195219) (lf 7305676342096147333132) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1171471) (lf 3506559) (lf 8117333085738890510356) (lf 1171471)) (node (lf 32439015923739) (lf 98961684070416) (lf 1062952873401057340) (lf 32439015923739)) (node (lf 121510733439179) (lf 9298077846437966217268) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 105014769303590) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 102259078152236) (lf 882798990016725028) (lf 14698127515)) (node (lf 1581121) (lf 918820090991181852) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 963875879145504832) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 12818645048) (lf 17249050865) (lf 17249050865))) (node (node (lf 88255274414894044026257412) (lf 864793393975787578) (lf 107756703383590) (lf 88255274414894044026257412)) (node (lf 8634058124478159274122) (lf 9150666010240467468316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623227781164) (lf 8043744298613848326220) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3277107) (lf 118760074444888) (lf 3277107) (lf 3277107))) (node (node (lf 102816619602099) (lf 1135020368882270286) (lf 972880879511109688) (lf 102816619602099)) (node (lf 47834460741651) (lf 119852807913516) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727329169461) (lf 891789698409218060) (lf 68727329169461) (lf 68727329169461)) (node (lf 3342681) (lf 945832893065134092) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 8707745985290935238668) (lf 1335435)) (node (lf 29140480991253) (lf 1135026965952036954) (lf 972888576092618808) (lf 29140480991253)) (node (lf 64327135158293) (lf 864786791604420654) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 860285395295158292) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 113262784528400) (lf 1062930883168108564) (lf 5570453523)) (node (lf 33539064504365) (lf 105558753935376) (lf 972885278631592004) (lf 33539064504365)) (node (lf 68725718491165) (lf 864791188845625398) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067049149) (lf 801734198536060970) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86322065875085) (lf 810743601377476654) (lf 6979780644) (lf 86322065875085)) (node (lf 46734412128261) (lf 819740898920677404) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274567) (lf 9150548936441364922432) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 1098981670956818492) (lf 3293453) (lf 3293453))) (node (node (lf 837765199679471754) (lf 927847087293972544) (lf 882798990016839722) (lf 837765199679471754)) (node (lf 59928551661581) (lf 1135006070465789996) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 981902372551442516) (lf 7449731119) (lf 7449731119)) (node (lf 3473729) (lf 666609714423037964) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033517067) (lf 3482023) (lf 990868890815528972) (lf 5033517067)) (node (lf 134702322573461) (lf 1116978477548142608) (lf 1098999263142838328) (lf 134702322573461)) (node (lf 103367511432038939215052822) (lf 6863008549512073887796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440295481) (lf 81370840555540) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182981059645083369476) (lf 819744752848519196) (lf 882786897804951572) (lf 10182981059645083369476)) (node (lf 95507501207548606221221916) (lf 1080976068271767568) (lf 9003002008747719229510) (lf 95507501207548606221221916)) (node (lf 778331) (lf 8855364996966898057270) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 1062942977796333610) (lf 1056879) (lf 1056879))) (node (node (lf 221207) (lf 1116999921649516590) (lf 1062957271447273508) (lf 221207)) (node (lf 126457663250626) (lf 7896071240443822080028) (lf 126457663250626) (lf 126457663250626)) (node (lf 7449976939) (lf 1080977167783411784) (lf 7449976939) (lf 7449976939)) (node (lf 3408159) (lf 909835982755938374) (lf 3408159) (lf 3408159))) (node (node (lf 11068532865973856059428) (lf 113262784528456) (lf 891806191687614506) (lf 11068532865973856059428)) (node (lf 8707854107422429315212) (lf 1135009369000722476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577380161132323242088) (lf 9298276025712291807322) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195211) (lf 76972793561100) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217707533) (lf 3219847) (lf 1098959680723779604) (lf 42334217707533)) (node (lf 135252682399922) (lf 95662343831568) (lf 909830485801779260) (lf 135252682399922)) (node (lf 66526426882121) (lf 9298023803242437673012) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905708437720) (lf 115461539381284) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1237141) (lf 1080971123422527516) (lf 8707836061681529323540) (lf 1237141)) (node (lf 1135012671898730652) (lf 1135024762163740688) (lf 9003002018643323879512) (lf 1135012671898730652)) (node (lf 942115) (lf 1116994970222919738) (lf 942115) (lf 942115)) (node (lf 2023663) (lf 1098976173398417458) (lf 2023663) (lf 2023663))) (node (node (lf 4362346513) (lf 864791194952532022) (lf 1098999263142838308) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 9150503880653881835548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 1135039055815114824) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309867) (lf 1098989367538212938) (lf 3309867) (lf 3309867))) (node (node (lf 16107700398) (lf 1080976071694614604) (lf 9002893911361545863218) (lf 16107700398)) (node (lf 7583948873) (lf 138546787188780) (lf 7583948873) (lf 7583948873)) (node (lf 16846315731) (lf 105012756004876) (lf 16846315731) (lf 16846315731)) (node (lf 3342675) (lf 765688909446594572) (lf 3342675) (lf 3342675)))) (node (node (node (lf 3154239499) (lf 95668450910254) (lf 7231925398996240449556) (lf 3154239499)) (node (lf 94905178124558541550600218) (lf 1116991671687872528) (lf 7969885260326791331908) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 1080962874132299828) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 105015977410598) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 13086818348) (lf 93465468026916) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 981870486713892892) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 1135012667535720512) (lf 1876069) (lf 1876069)) (node (lf 2105593) (lf 134153237332024) (lf 2105593) (lf 2105593))) (node (node (lf 56628540137479) (lf 918836589504331834) (lf 1062952873400696870) (lf 56628540137479)) (node (lf 7315497035) (lf 819750793317302316) (lf 7315497035) (lf 7315497035)) (node (lf 132507057823949) (lf 9298140910026889052236) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359031) (lf 1098997069152944216) (lf 3359031) (lf 3359031))) (node (node (lf 133602810945683) (lf 131948912214051) (lf 1098981670956531768) (lf 133602810945683)) (node (lf 102158438020455122562727954) (lf 1080981565829988396) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434528969722038816768052) (lf 945832893937762316) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3490139) (lf 1062926485121597452) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 106663500726410) (lf 3342697) (lf 9002902897670079692812) (lf 106663500726410)) (node (lf 33538930286613) (lf 1135039060579942512) (lf 1098989367538040888) (lf 33538930286613)) (node (lf 48933972254741) (lf 1080959575597318190) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 882786897200971796) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 117660831105040) (lf 7453331363877431509012) (lf 14161191059)) (node (lf 68723570860077) (lf 1116998268757737488) (lf 8707854102468317904964) (lf 68723570860077)) (node (lf 12839492372788570325020) (lf 9150449851752004452406) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 139104664527069) (lf 882810541734133802) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 878307492130979886) (lf 891816085010481188) (lf 121506572230797)) (node (lf 97926681115943859833552900) (lf 9150404801462079504412) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 9298239982621621616704) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 909834883244310596) (lf 3457297) (lf 3457297))) (node (node (lf 8633913991695749628042) (lf 963877535526600768) (lf 1098971775351849002) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 918834384642424876) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 1117012562409111636) (lf 16175194287) (lf 16175194287)) (node (lf 3178821) (lf 7969660049559096819724) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624254603) (lf 3228021) (lf 9003074034455920082956) (lf 13624254603)) (node (lf 134152566751380) (lf 102258474057744) (lf 7305793462074738245692) (lf 134152566751380)) (node (lf 135804250415303) (lf 8855256909476329340980) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926621024313) (lf 1098959680724262932) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12147925139) (lf 878307490923020316) (lf 7969885233938512265236) (lf 12147925139)) (node (lf 106115557187741) (lf 963883575726948368) (lf 9002956974950468698186) (lf 106115557187741)) (node (lf 17181671640) (lf 9298122883533751631926) (lf 17181671640) (lf 17181671640)) (node (lf 1007711) (lf 882810542271004722) (lf 1007711) (lf 1007711))) (node (node (lf 516111) (lf 837768497676632116) (lf 108858631045156) (lf 516111)) (node (lf 57729259987013) (lf 918820090991411228) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 119852807913544) (lf 7449960491) (lf 7449960491)) (node (lf 3195173) (lf 108858631249990) (lf 3195173) (lf 3195173))) (node (node (lf 25841409253391) (lf 119857706909768) (lf 1062942977796407338) (lf 25841409253391)) (node (lf 7449731147) (lf 105558753935404) (lf 7449731147) (lf 7449731147)) (node (lf 1990771) (lf 12818571320) (lf 1990771) (lf 1990771)) (node (lf 3342667) (lf 846753699786440716) (lf 3342667) (lf 3342667)))) (node (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 945837291111497748) (lf 81000834017446539126980612)) (node (lf 66524279136309) (lf 981880382318559248) (lf 945859282820808764) (lf 66524279136309)) (node (lf 16711885015) (lf 963869282075738164) (lf 16711885015) (lf 16711885015)) (node (lf 8389615707) (lf 120959097602084) (lf 8389615707) (lf 8389615707))) (node (node (lf 14496743572) (lf 1135014318951071772) (lf 9003001981259928535060) (lf 14496743572)) (node (lf 532543) (lf 1117024657037197328) (lf 1099008059235991656) (lf 532543)) (node (lf 1990885) (lf 981886979388637242) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 107764957872184) (lf 2105473) (lf 2105473))) (node (node (lf 352291) (lf 927848737836482614) (lf 801734195516096550) (lf 352291)) (node (lf 113813212455051) (lf 8855364982673246896156) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722466349) (lf 8855365009061525962828) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359023) (lf 115461539561554) (lf 3359023) (lf 3359023))) (node (node (lf 32439150206995) (lf 1135019269370642508) (lf 9002956961756329164850) (lf 32439150206995)) (node (lf 5167980561) (lf 981896874993221676) (lf 5167980561) (lf 5167980561)) (node (lf 68727597867123) (lf 860285394758287372) (lf 68727597867123) (lf 68727597867123)) (node (lf 3424599) (lf 6936777489418304241676) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13892706443) (lf 10939105296) (lf 8117369114535909539860) (lf 13892706443)) (node (lf 138001394393259) (lf 100061195714576) (lf 7748542345840383574084) (lf 138001394393259)) (node (lf 1126020867820175514) (lf 8855419039062914973748) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68727329235005) (lf 108858027065382) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 18143888187405) (lf 10939433004) (lf 846774590507466788) (lf 18143888187405)) (node (lf 1597507) (lf 783712101901647900) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 8855355995265201438784) (lf 7047258149) (lf 7047258149)) (node (lf 2105537) (lf 909830485197799484) (lf 2105537) (lf 2105537))) (node (node (lf 1400875) (lf 102265520816186) (lf 108858631045158) (lf 1400875)) (node (lf 42336231399437) (lf 95663149137964) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399416036) (lf 963883575726997582) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277113) (lf 1062970471157170268) (lf 3277113) (lf 3277113))) (node (node (lf 8929061901273753084066) (lf 138549404860500) (lf 972885277557686328) (lf 8929061901273753084066)) (node (lf 1089990970954113218) (lf 1117024657037197356) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664576181) (lf 990868890211549196) (lf 139104664576181) (lf 139104664576181)) (node (lf 3277149) (lf 7453331359479384997900) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 8707709956493916209164) (lf 286725)) (node (lf 33538930286643) (lf 1117010368419266646) (lf 945864778902454328) (lf 33538930286643)) (node (lf 64327403610195) (lf 9297969756748374245422) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298276040563618513076) (lf 1098983321835044876) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971784716) (lf 105564055535632) (lf 882786895388934164) (lf 1224996691971784716)) (node (lf 9224227824150619963546) (lf 927843783054671888) (lf 9002920942854914785348) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 9298276004821570879540) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 118753631862822) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569869) (lf 119859854393388) (lf 1062947375842476068) (lf 51131384569869)) (node (lf 1614019) (lf 6862999529118679597084) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 963875879145603136) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 990896933999181884) (lf 3285391) (lf 3285391))) (node (node (lf 58827831894059) (lf 1116994973108994106) (lf 129749620686886) (lf 58827831894059)) (node (lf 7315497029) (lf 98960878764076) (lf 7315497029) (lf 7315497029)) (node (lf 1957999) (lf 8043744299713359953998) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 129749620686943) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 9002920912068589207564) (lf 4630683653)) (node (lf 33538661720085) (lf 864776894657298448) (lf 1098993765584617528) (lf 33538661720085)) (node (lf 64327135043605) (lf 8855364992568851546158) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 945860935041040404) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 136350381572112) (lf 8707709960891962720276) (lf 14161436819)) (node (lf 35738221912093) (lf 117653516124176) (lf 7748542346939895201862) (lf 35738221912093)) (node (lf 121510733389981) (lf 981884780365283382) (lf 121510733389981) (lf 121510733389981)) (node (lf 9445872513900345131196) (lf 945849386612178986) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 846763051944411276) (lf 95663149137955) (lf 1062952873400696868) (lf 846763051944411276)) (node (lf 47834058006599) (lf 7896044218846057807900) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820872) (lf 981896874993221704) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326229) (lf 990899676537126980) (lf 3326229) (lf 3326229))) (node (node (lf 59927477723179) (lf 1116998271643877440) (lf 846770195413827626) (lf 59927477723179)) (node (lf 121509793800333) (lf 864793387331960876) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040714415) (lf 8855419057754612645974) (lf 16040714415) (lf 16040714415)) (node (lf 3342661) (lf 801717702841630732) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13624500363) (lf 3375481) (lf 882786895388770324) (lf 13624500363)) (node (lf 31339772796951) (lf 5637505040) (lf 8707746011679214305340) (lf 31339772796951)) (node (lf 972895731106496662) (lf 9150422829054728552500) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 113643491687329514818043960) (lf 12818251812) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5838659591) (lf 927848736091652124) (lf 9002920916466635718676) (lf 5838659591)) (node (lf 106115557138589) (lf 119852807913488) (lf 8707836095766389784658) (lf 106115557138589)) (node (lf 843877) (lf 8855301948771138011194) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 972882534818578482) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 981883685752750132) (lf 990907372917112868) (lf 1564827)) (node (lf 7047028805) (lf 1080949679992668188) (lf 7047028805) (lf 7047028805)) (node (lf 15906726091) (lf 1080981565829988424) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 972888576562495562) (lf 3162407) (lf 3162407))) (node (node (lf 11745452175) (lf 138551552344136) (lf 97863514652722) (lf 11745452175)) (node (lf 113813011087502) (lf 112155286896684) (lf 113813011087502) (lf 113813011087502)) (node (lf 7718199347) (lf 12818645087) (lf 7718199347) (lf 7718199347)) (node (lf 3293521) (lf 765688906225369100) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13691363466) (lf 3383707) (lf 6936741465019331723284) (lf 13691363466)) (node (lf 1405189058732695604) (lf 98960878764048) (lf 990895279094595644) (lf 1405189058732695604)) (node (lf 51133398278219) (lf 918833285667848244) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 129749620613156) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 100066497314860) (lf 801734195516096548) (lf 10537361555)) (node (lf 1564859) (lf 837755296490553372) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 918839882200711232) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 118760074313784) (lf 8658034753) (lf 8658034753))) (node (node (lf 10773348927599370608674) (lf 1116992774085738550) (lf 97860293378086) (lf 10773348927599370608674)) (node (lf 8043708269824413548682) (lf 8043744272225569259548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016382146554406048989228) (lf 1080976068271833164) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162419) (lf 1098993765584724050) (lf 3162419) (lf 3162419))) (node (node (lf 92487031319406406334308386) (lf 1080977171206242382) (lf 9003074055346641010738) (lf 92487031319406406334308386)) (node (lf 1513271052682723344) (lf 1117005965339246636) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 68727597867061) (lf 882810539720867852) (lf 68727597867061) (lf 68727597867061)) (node (lf 3227993) (lf 882782497342423052) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 155659) (lf 3309923) (lf 7748515293456293724172) (lf 155659)) (node (lf 33538661834789) (lf 1117012565295038554) (lf 1062958370958917688) (lf 33538661834789)) (node (lf 51132995624981) (lf 837765193840148526) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748852) (lf 105013292875796) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5570207763) (lf 112161125400592) (lf 972858889278521364) (lf 5570207763)) (node (lf 35738222026797) (lf 105557948629008) (lf 8707809066472044118084) (lf 35738222026797)) (node (lf 68725718556749) (lf 8855274924974350483510) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067245789) (lf 129749620613158) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 136352529055788) (lf 108856349229092) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 8855247889082935050268) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1135012667535818816) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 1062954528037240892) (lf 3178765) (lf 3178765))) (node (node (lf 90068884532267569981440010) (lf 107215269199936) (lf 8707664936990316838954) (lf 90068884532267569981440010)) (node (lf 7315496973) (lf 963869282075574316) (lf 7315496973) (lf 7315496973)) (node (lf 7584210991) (lf 8855419053356566134862) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 1099008059235991647) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 3408241) (lf 972854492306014220) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 963856087935844368) (lf 1098997064119550008) (lf 93091568025198314593337364)) (node (lf 65426781003799) (lf 8855419035764380090414) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 990896931314827284) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 89620667007004) (lf 7748515297854340235284) (lf 46732801187861)) (node (lf 68723570810925) (lf 138546787188752) (lf 9002956972751445442630) (lf 68723570810925)) (node (lf 16980353181) (lf 918834385179476022) (lf 16980353181) (lf 16980353181)) (node (lf 9445872510601273245884) (lf 990885382885965866) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 990895282651824268) (lf 981880387217866798) (lf 972885277557686308) (lf 990895282651824268)) (node (lf 127008023109831) (lf 7527136358968959959068) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044872) (lf 113255335444552) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490077) (lf 1062957271447494724) (lf 3490077) (lf 3490077))) (node (node (lf 59926403915789) (lf 112161125400648) (lf 8117450191423830261802) (lf 59926403915789)) (node (lf 990904631520952460) (lf 963872580610506796) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 70926084186217) (lf 9298276023513268551766) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260743) (lf 891789696731217932) (lf 3260743) (lf 3260743)))) (node (node (node (lf 15944059559941) (lf 3506553) (lf 990873288056274964) (lf 15944059559941)) (node (lf 65424633159703) (lf 136347495268368) (lf 8707755018878469062716) (lf 65424633159703)) (node (lf 1777753) (lf 864790090139303988) (lf 1777753) (lf 1777753)) (node (lf 141303956283609) (lf 108858027065380) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1761431) (lf 981874339434151964) (lf 8707809040083765051412) (lf 1761431)) (node (lf 864795044787683484) (lf 981902372551442448) (lf 1062964968028962898) (lf 864795044787683484)) (node (lf 942183) (lf 102260219117626) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 97863514972210) (lf 2056439) (lf 2056439))) (node (node (lf 104463940632718) (lf 1135006070465912884) (lf 1062968266563715108) (lf 104463940632718)) (node (lf 50033081294923) (lf 7896125283639350624284) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 1117012562409111624) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 1062960575552520266) (lf 3162411) (lf 3162411))) (node (node (lf 1581231) (lf 112163272949836) (lf 846774593460338738) (lf 1581231)) (node (lf 5302231113) (lf 119852807815212) (lf 5302231113) (lf 5302231113)) (node (lf 16443662515) (lf 666609717040283660) (lf 16443662515) (lf 16443662515)) (node (lf 3227987) (lf 7453250294686092181516) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1140973575) (lf 3539327) (lf 8707628896098669903892) (lf 1140973575)) (node (lf 67623924949035) (lf 963869282075574288) (lf 1098981670956892220) (lf 67623924949035)) (node (lf 138003542139091) (lf 8855364995867386429492) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 93464864047142) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 105564055535660) (lf 891806189405683748) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 927827290380140572) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 981890277923422272) (lf 1990851) (lf 1990851)) (node (lf 2105597) (lf 6980100152) (lf 2105597) (lf 2105597))) (node (node (lf 30239724199943) (lf 878307492936286266) (lf 118753161838630) (lf 30239724199943)) (node (lf 1679437) (lf 9298239962830412316700) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 8855401037858544992332) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309875) (lf 118754235899992) (lf 3309875) (lf 3309875))) (node (node (lf 100617462112403) (lf 117660831105108) (lf 990895278289027128) (lf 100617462112403)) (node (lf 102158438020456222141603906) (lf 131948912214060) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582389332) (lf 909832137485139980) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3359067) (lf 972854491232010252) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597579) (lf 3228009) (lf 9002893890470824935436) (lf 1597579)) (node (lf 64324987412517) (lf 1117024659922944112) (lf 990902974870536248) (lf 64324987412517)) (node (lf 51133264076869) (lf 918829986596061230) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 105013293023252) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 10939432976) (lf 1098959680723943444) (lf 10134659219)) (node (lf 33539064504349) (lf 963875879145439248) (lf 8707836088069808390212) (lf 33539064504349)) (node (lf 12839492372788973043788) (lf 7527136373262611120182) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 141304224719085) (lf 105014769418282) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386186389) (lf 819750800632234030) (lf 129749620293668) (lf 103914386186389)) (node (lf 97926681115943860034904130) (lf 7527091322972686172188) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 9298122889031309770816) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 891820491177246788) (lf 3326221) (lf 3326221))) (node (node (lf 1053944579064422562) (lf 927848738507571264) (lf 972870983906426922) (lf 1053944579064422562)) (node (lf 59929625468941) (lf 837769590141796396) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 1080981565829988436) (lf 16175194347) (lf 16175194347)) (node (lf 3506497) (lf 6936642381429482881036) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597722763) (lf 3506545) (lf 9003001976861882023948) (lf 9597722763)) (node (lf 134702859460757) (lf 1134992876326060048) (lf 129749620686904) (lf 134702859460757)) (node (lf 119311441748167) (lf 7084369478396991160372) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077785) (lf 1062954525352886292) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 83418980840616371454885892) (lf 878301993364799516) (lf 8707745989688981749780) (lf 83418980840616371454885892)) (node (lf 95509714830349899919687724) (lf 1117004865827602448) (lf 1098987168515031110) (lf 95509714830349899919687724)) (node (lf 778327) (lf 1116992771199762486) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 1098983323848310826) (lf 1056863) (lf 1056863))) (node (node (lf 221199) (lf 1135002774548742190) (lf 1098986069003108388) (lf 221199)) (node (lf 126458200121538) (lf 8855301932278463594524) (lf 126458200121538) (lf 126458200121538)) (node (lf 8255283307) (lf 1117005965339246664) (lf 8255283307) (lf 8255283307)) (node (lf 3490079) (lf 945864779774967878) (lf 3490079) (lf 3490079))) (node (node (lf 11068532865973856059404) (lf 10939433032) (lf 8707755008982864412714) (lf 11068532865973856059404)) (node (lf 1062970472097415308) (lf 105557948629036) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194349) (lf 9298276037806919712880) (lf 16175194349) (lf 16175194349)) (node (lf 3244363) (lf 1062926485121433612) (lf 3244363) (lf 3244363)))) (node (node (node (lf 24740957888517) (lf 3375485) (lf 81367618863124) (lf 24740957888517)) (node (lf 1107989974220161174) (lf 927837185984806928) (lf 8707773033276978577468) (lf 1107989974220161174)) (node (lf 66526426865737) (lf 918833285130944564) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754200477912) (lf 115455096930340) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14563860629) (lf 1116982328255512604) (lf 9002983966861419020308) (lf 14563860629)) (node (lf 1135011022429913244) (lf 1080983764853276688) (lf 1062968266563846232) (lf 1135011022429913244)) (node (lf 106994141370981130044981282) (lf 1135009369000837178) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 1098983324385181746) (lf 2023615) (lf 2023615))) (node (node (lf 1335331) (lf 878307492667850806) (lf 129749620686884) (lf 1335331)) (node (lf 99740291233316286277107722) (lf 9298077833243826683932) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1941613) (lf 1135043453861691464) (lf 1941613) (lf 1941613)) (node (lf 3375405) (lf 972892981051457618) (lf 3375405) (lf 3375405))) (node (node (lf 1466419) (lf 1080976073842098252) (lf 9002902918560800620594) (lf 1466419)) (node (lf 5302198289) (lf 927853678659469356) (lf 5302198289) (lf 5302198289)) (node (lf 16846315699) (lf 76972189597708) (lf 16846315699) (lf 16846315699)) (node (lf 3424597) (lf 8707628891700623392780) (lf 3424597) (lf 3424597)))) (node (node (node (lf 3154239495) (lf 13086916643) (lf 7305712375291212873748) (lf 3154239495)) (node (lf 103916399648939) (lf 1135006070465789968) (lf 8117459212916736180292) (lf 103916399648939)) (node (lf 1126020867820241098) (lf 1116991671688134708) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 70926889558077) (lf 107764957872166) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698373275) (lf 112161125400620) (lf 1062942977795899428) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 1080949679992438812) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 7600977398250670227520) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 134148203995192) (lf 17249018049) (lf 17249018049))) (node (node (lf 10847144912193109418018) (lf 918841538850160698) (lf 1098981670956531750) (lf 10847144912193109418018)) (node (lf 5167996941) (lf 837765192095219756) (lf 5167996941) (lf 5167996941)) (node (lf 139104396091597) (lf 9150666036628746534988) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424567) (lf 1098997064119607384) (lf 3424567) (lf 3424567))) (node (node (lf 102816619585683) (lf 131952334995540) (lf 891820483057057848) (lf 102816619585683)) (node (lf 102158438020456222074355730) (lf 1117010363385823276) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676543674628493180980) (lf 972882532268441612) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3539291) (lf 1098955282677432332) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1409392645) (lf 3178861) (lf 7748542315054057996300) (lf 1409392645)) (node (lf 64325524332597) (lf 1135043458626453624) (lf 972892974139195448) (lf 64325524332597)) (node (lf 64327403610133) (lf 1116988373153153070) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130775) (lf 891817739512496148) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 119857706909712) (lf 7748479269057321205780) (lf 12013723795)) (node (lf 68723570860061) (lf 1135012667535654928) (lf 9003002007648207601732) (lf 68723570860061)) (node (lf 14832853197) (lf 918834384642572342) (lf 14832853197) (lf 14832853197)) (node (lf 139104664527037) (lf 882798991828877354) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386137229) (lf 95668450951214) (lf 909830483788398628) (lf 103914386137229)) (node (lf 13691822274) (lf 7084387479601361141788) (lf 13691822274) (lf 13691822274)) (node (lf 16577781959) (lf 9298276011418640646208) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 945863686705791044) (lf 3490065) (lf 3490065))) (node (node (lf 33538124898341) (lf 981890282822516800) (lf 7231970447087142141994) (lf 33538124898341)) (node (lf 130306960629963) (lf 927841584031383596) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943823) (lf 1135026961187029076) (lf 16040943823) (lf 16040943823)) (node (lf 3195205) (lf 666609717644263436) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11476787339) (lf 3277173) (lf 765693303332306964) (lf 11476787339)) (node (lf 1098981675319574676) (lf 105557411594256) (lf 7453367414664683094076) (lf 1098981675319574676)) (node (lf 119311441649815) (lf 9297978767246163886132) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 12818104356) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99516339626131) (lf 107212853280796) (lf 891794097059708948) (lf 99516339626131)) (node (lf 139101174472891) (lf 1080977167783411728) (lf 9002983996548232970314) (lf 139101174472891)) (node (lf 1802456) (lf 9150666024534118629430) (lf 1802456) (lf 1802456)) (node (lf 974959) (lf 882803389875388466) (lf 974959) (lf 974959))) (node (node (lf 778255) (lf 864790095440904244) (lf 1062958370958917668) (lf 778255)) (node (lf 5973286983) (lf 927827290380369948) (lf 5973286983) (lf 5973286983)) (node (lf 8255266859) (lf 131948912214088) (lf 8255266859) (lf 8255266859)) (node (lf 3227941) (lf 1062958370959122502) (lf 3227941) (lf 3227941))) (node (node (lf 61026049810471) (lf 119859854393416) (lf 9003074050948594499626) (lf 61026049810471)) (node (lf 131405532717255) (lf 963875879145439276) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 107764958093380) (lf 7852679251) (lf 7852679251)) (node (lf 3178833) (lf 882782497342275596) (lf 3178833) (lf 3178833)))) (node (node (node (lf 81000834017453136196747268) (lf 3473789) (lf 81370840088596) (lf 81000834017453136196747268)) (node (lf 66524816023607) (lf 1080959575597105168) (lf 9002956967253887303740) (lf 66524816023607)) (node (lf 1777879) (lf 981883680853655604) (lf 1777879) (lf 1777879)) (node (lf 8389615675) (lf 120952655151140) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 95668450738220) (lf 1098959680724336660) (lf 1269787)) (node (lf 516155) (lf 1135039055815114768) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 1116994970223018042) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 107758515421240) (lf 8658067577) (lf 8658067577))) (node (node (lf 417827) (lf 107214598209590) (lf 93462246801446) (lf 417827)) (node (lf 120410282221707) (lf 981870486714220572) (lf 120410282221707) (lf 120410282221707)) (node (lf 68726792429613) (lf 9150512914241415659596) (lf 68726792429613) (lf 68726792429613)) (node (lf 3408175) (lf 115455701016658) (lf 3408175) (lf 3408175))) (node (node (lf 63225878454323) (lf 113262784577614) (lf 8707836078174203740210) (lf 63225878454323)) (node (lf 7583932433) (lf 1080976068271767596) (lf 7583932433) (lf 7583932433)) (node (lf 66528306159701) (lf 801717705861644300) (lf 66528306159701) (lf 66528306159701)) (node (lf 3490135) (lf 7969795157547918180364) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13892968591) (lf 95668450738192) (lf 801722104512135188) (lf 13892968591)) (node (lf 102816351084699) (lf 963870381587218448) (lf 7969903274725300846660) (lf 102816351084699)) (node (lf 1126020317460381850) (lf 9150566944242804670516) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 68726792364093) (lf 111063492804646) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537319477261) (lf 13086916652) (lf 882803388063301668) (lf 33537319477261)) (node (lf 565315) (lf 7527055294175667142684) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 9298077853035035983936) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 945860937725395004) (lf 3162371) (lf 3162371))) (node (node (lf 32438747504683) (lf 107214866645050) (lf 1098987168514752550) (lf 32438747504683)) (node (lf 59929625469003) (lf 1116988373152940076) (lf 59929625469003) (lf 59929625469003)) (node (lf 1080994218402152652) (lf 981897974504915022) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3326265) (lf 1062970465587028060) (lf 3326265) (lf 3326265))) (node (node (lf 8929043885775664726162) (lf 138551552344148) (lf 990899676335603768) (lf 8929043885775664726162)) (node (lf 981902380672499858) (lf 1135039055815114796) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028069) (lf 105012756545548) (lf 139104933028069) (lf 139104933028069)) (node (lf 3293533) (lf 7748479264659274694668) (lf 3293533) (lf 3293533)))))))
set_option maxRecDepth 524288 in
private def p35339 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c3e8442da65a48bc18f84d309a205a400984f5085a4854023803d2686465c7f7935307120d1c3838317269a48b2216c37108594d46092806a885b05a4996922f063e16fc90f84d309a200bc00984f509be13749a4842d0f3a1c043d9933d86ae119420147d1a65a144218fc169063e48b428691fd0fa24cf48cb803b008e4dca9a3c39306f24d7299ec7d106de0c7c916911302b214348fe937102d200bc009932d245e13d427084dd267a47b40cf93770e761c043a793511fde00f490a806b06f21504914818d024209a41358241268d4d463e8831f245a14341c491fca687137c26e841126a14cf699e83891fdd4cf61b7803d242a01ac1bc812524511f4618f922d0a1a47f417f911302b205a4996922f09ea4d24216879d0e02201c3838fef007a00ec90a91970a824dfa385c6a305a91c1e27a932d245e05a428691fd269210b43d2870b0e86444c0ac93710026138426e8707232e4b8c0b581ab040a085c8f6935523891c1e3d2870b0e86444c286933f23f90c7e18f9112885b0bfc18c80231fde00e499e431f8aae05a49968511085a0c7a382c4d7103e214c403442d8a720dd49a1431fa42a45bc0b4803d1fde008402391970a76155c9968511268a056427a84df09b2145c971873b0e02201c26b830124120cd41ae831e82d34cb491784f509c2137c26d911302b24de421691fd0a1a48b400e8705211e00949c0916f0a2e05a439d87410e021c1c403883f26fa48a43e883030a72135a3e8d21507321f429c0c5bf0b82487c05391c4a6fb19e421285f68fa31f441b54705a2de4cb4917911326f2138426f842d23fa007404d91c5011205642e084f50a1a48b49be873b0e02027490f8705081a48a440383050a2e135c29c921507320c7a9bfc4d70a2e45ba9bec15910463fbc0b381ad26d247b2411c159004206bc0b64705860a1cec39f87410e021c1438387cb104620fc1fa85f726d6119433a867923da48a409184b306de0e9c1cc8fef242a06bc2d8937b8a72159a9bcc4e109be08b410b908f238a026c00e442da6f21d0c38587a5222600a417f932d245e13d427084df003a10b48478427068e0c6a9b9cfef06fa4852216c0890e861c2c3d2873b0e021f2c17f932d245e13d404d809d238a487c2e0841107e60c6c2169372a6f3444c014815909ea05aa9bbc1590452067c0b653758a7606a42b3537389be136419e833724114dc62869113005247f29b7c27b029d4db63d09367908a208a0b4c15b265a48bc27a84e109b61434889922d02d205ac0d181ad042e4d9c8cb536b84524d7e33d85f6a65b142c916932d2226143c8fe802909ea4b8c9af91130a1e47f401481590a1648b427a84e109b606bc0d181ad1fde465c8f6819b04ee47140b58215211e4da608f8062a6cf066c8f6827723894d9640f8566a6bf444c28791fd00520bfc285922d09ea4d7c9b2934906314d96889850b245a4d1428791fd005213d49b1c7a50e164d863a192e2a6bf0dec1ca935da42a00f47f7532d8e861c2c3d291130a1e47f401482ff09ea4cb41c38318a65b143c9a491fc8fa31f442128415245211b490f47d18fa220fc99685f70cf248a29adc707107e17da9acc4f525c54d5e31580d304ad4d5613b8200a6a706848895351a43e11b4201534f8f66214c3ce534d8f421c14411934b8b62159a9a4c34724554d1e10091c4a68714349169113268a48ac27a84d9005e0c0c2d893430ace4c2c1aa5345834606bc8cb803b1fdd4d0e00b83b907760cd490453418f66214c39d533f804605740d0850902d14cf617f9337211e3b9c18c80231fde4cee01b933981aa053a99bc505004e109c18e5335874e0c8a999c415011e02da998c507045a05b2997c62b01a61122996c46508da487c18285bf011e0fd2995c0b726531d04391c82b0e454c9e3d988530e1d4c8e01d80628adb0c2c99145698ada13242b453258a720dfc2b553238aa6011c1b453218bea133c296531f8cde0a0a04bc099012e053a98bc517000e14b498b8746a63b169c1e446af860e0c7a356c6ad0d8e1aba90bc163046a485a3a6d2fd029d1c36386874ca637214c3d95319860e0c8a3d4c7010f51001e00380010a2e05e298bc85310254c1e1839306a62b214c3a753138026030a988c0cf029d1dfe386877ea61f1c1c3e8530d8a2a0caa40ac3a506451c0e38188148edb1c1c3b647ab8e061eaa3ddc7b7108a1f3a190c30706411d263a488550ed11d561aa87bb0ea94c2e3d98853103d4c2642a8748a60f143c19153058136030a3ddc70b0f751d463a488550ea14c0e42987468ed71dac3a9c8450ea54c0628b852c8e3b02740614585906a1c722c0c58509b6160297fc0d100394bf6065801ca5f719a497cc0ed08f54bde1ad83c8827b04f409b865f04ea1a1c97ac78110ce215a17ac2dd05e9183e02880868c13183c26e8608a5e70a5466252178136173c0ff4381870247fc1be921687030e041c991f8a5e303a4076836aa5df051409652e786964912971c15902d14b8697192e725c14bb67ee8fab042e4022973d2e7225208248e852e3a5c6087c103821b22114bae4e983eb13a14ba636686c701d60a12973c20d044643f2972c30d06160c1c924925924be49ac1bc846713a54b8697092e3a5c6084c11490faa5c7446410791caa5c3442c8e0821723e94b7e8f885b123e5) (ReplayFast.packedGroup 6 0x59e0ac816682db05640b641eb82be07aa0f3c15f03cd0bce16e82f285e30b7417842ef85ba0bba18cc2ff06310c5e17f8316863b0bfc18e43f3860a0fca195c30106550cb6180832c87df0c141f743f7860a0fda1f8c30507e111ae25a846a8e671e6c39947998f361e623c4c79b0f111de63cd87788ecb1e6c3b24141900a0502397c8050e5d1e3640287f48e3f201438f47458f1a1d1238bc78d0e2d1dc63c687708023200c00847ff90061ffa3f5c8030fd51f1e40187c68e2b200c38a47d390061f4a419c83510651d8641a87608eb720d43ad47d7909a1f5a3b9c84d0ee51f7642687dc907f216c42c47f190b61fc23c1c85b0f051d6642d8758901b219c406470990ce1c223f7c8670fdd1e0643387808eeb219c3ba482b905620fa3fec82b0ff91fa641587e88f1720ac3c5477d90561df23fdc8450ff51f0e42287c28f6f21143db4711908a1c423f2c8550fc91f0642a87c08ef721543bd480790a6201a37fc8530dfd1f2e42987ca8d8b21bc362486590d21b12408c86d0d89203e43586c4901b219436244d7901a135a405c80b09ad202640484d6900f201c26b47399022135a39bc80f09ad050639b81408e671ce40a047098e660502008c70900211bfe37f80108e0f056427f870684e30b7c138427385be09ca13ac2df04e911a625a8468886312dc2184433896e10ca21ac4b708690d4e181835286af0c0c1ab435186060d421fac30507e94f7e0b093de902b0c1c40a53bb85ce4eea9dcc2e527714cd61839334a79305849e453bd85ce4ef29e2c30d27894e5e2a09396a69b0c2c9a6533d86164cf299bc2ff266d208e2818822a65b0b7c996534586164d1298fc2e7263d4bee25492fa839b0bac0e6419582c206520ccc1610331065e0b0819686db0c2c1b6436786160d9a1b2c30b06c90956174825484b30ba412c43fd861a0ff2144c2e705110a0e173828285030b9c140419b82c2066a0fdc16303f507fe0b181fe87ff0c341ff433786120cda129c2e904a5095e17482568407058c10141fd82c607f2100c163040106760b0819c866b0c2419a433186120cc2199c30906650da6185836886d70c2c1b54403861a100a17dc2e505f54bde2cd92f6a5e30c2c97853ab82c24eaa3d9c1630f654d5e1749356a6bb07a49ae80b6a7c70544028860f026e042239ac7350281045e08b814ea7c3009c18d47df900a1f7a3bbc84d0eed45ee3388c7ea0bb41748bd53df838e00fc0cc53dd8e4a210240ac50d10294f6e2b7857309e54a2603d801c86370bfc18d517985d218840668256a1934324203841f083642ba864d0c9082a104485850c9a192109c9444401861a100282ed3db20ba109c8bc53db882a104482d53d981c204329ebc41525154f56213841525191cc63cd8730a7a7039433183eb08d14eee3358282a2634eec8969047081e44c29e8c5990b2e13ca9e7c2e9019a094a425c84d10954f366858d1307d634629e5d0b925321024948538da1ba4a7c20992cca3030bfc01380b5271a0c6a200c5d9080145ee8309181082645ea92fd0a924be104c9244401814e10029e4c30b0aa613ca142c2e705090c8e1cc8322a78f050c09553c5813a100a9e1c203003a0644079828683d3057c0f44cdf96c6337c1488d0ca7832fdc1f58bfaa77f0c3404e8400a77b19ac14253bba776412c205904ea777108c2099146a7731bc417d53b7861a100280ed01d0776409a9dad27b07764a1a9d9c2e505920bea9d8c07103890a1e1738286a75f0b9c3358286a75b03ac09653ab8aa6011c0cd53a98dbe179c34253a789f614b20c4c15d006206229d2c15d006206329d1c6f909894e865508b3d00a22f1a940c38d07120ddc940539f8d9e1b1c32b539d8dc21a129cdc0cf08911d5618185410eaa4e5a9ccc02327294e5e0ae803503194e56280831c8f4b200c3d25393811e0094116841526624e4699480b48e4b200c392538f8a161a7c303538d8f4e1c9e3c68726a717138c2728672a713136c26e8672a70f02bc086538585ca1bf417d53838dfa130a9c0c58f05c601c40e1537f90b2216c41753798dc60bca9b9c2ff070e140418c537189fe19ec2b5535d8ece1c829acc6fd09894d5601a818a8ecf214c3b35353a6a6141c28192a4a6a744d427f913684a30b84128534d81da03a41b353478f1e1d76433875c8e57216c39546678cce19942795345807a0da29a1c0e308d54c7603f931ca67b00f41b5532d8cc60394139522985ce19bc2cb86da8fa30b9c33886da8f67176405381fe8e9f0864213808d016d1d1e27e816a8e0f08a40d6816c8e03047c061416982d248aa32cc5b10ac919560ac873b0f3a204c0b5831b0bd214b226ac6590d921952269c12100d110b69718569072f4d9c39f431f8cf20e5c2b54169a65a48bc27084df09ba13647738169002600bc18f84cf09a213542df85c1243e471421691fd0a1a444c916934509a64854023803d232e3fbc01093590e761c043a3874f031a09a48b78203048605ec0169209066e110c220825889a705a421691fd0a1a48b48899345265a48bc18f85bf243e134c268802f002613d426f84dd080611941ba85b106ae4c2c2b3442da65a48bc18f85bf243e134c2688169005e004c27a84df09ba10b49148421268e4d2418b879d0e021ecc3838fef007a4cf490a4707885a48a40b49347061e)) (q (ReplayFast.packedGroup 6 0x52b673994ad1cee530c3aa8e8b0c7250ac74854c9804a52d2a63d32902d5530e36686d7297750ac32854ad82961b640a68509005205ac3a1873d0e4a1c0ca5d8e0f01ba52b405a84270846104c7488e891d021734a61862f08c20ff4745846d298a39ec1e48332a98b0cf428a93a6a98752ec70780290a1205ac3a18725295a02d42138e9108463a2436c86cd0c121a74a60c5bb297f0bac17281d4a977036ca5d54bd886e4efaa5dce851ce652e43aa863f1d1552e636686d70cad52de17382e903fa07ec3d994250b9e02247408e0f1d22105411680250a0e52d69c8816aa9671c9405a54b182da17d44158740a95f3a340d78dd4a95b0b9c1748089011a07ec73854ab8b9a4f12a54c2a510a9529e16f865f101951362eb944ca94b197c34354a383ea02a42e6823ca94300940b2444b819e1304364844aa93f185422a86408e431c8405a549d86924e9aa4dc0f70ce211ea9f4d3e905ed5266070865f04e55106159817f2881525e3c18864a92b1d1439c423f8bb608faa49c5090635314e14f8c52a923524491b863b25b9524631b863f2475523e2ad868aa91b034c226548b8c2a1912a44c0a50142053a096c12d275a03a40cd548781d60b04093548585ce03ac0a754838946130aa40c0eb050d51fea3f94811aa60f6469b548187ae0f846c8547f95ba2b041ea8aaca8fb169c03f83caa7e701f49f952538192494aa3dc28f02fe5062a3cd31d00fe169ca3bd3ab039951d6102942525c151c601d9470a8e70b2c9dc4a7594ea0c62a38c54903314d1e9a381c2a8df085c8ce546d8b0e16eaa31c17f051e06dc3ab875b0eba1e540e186b505e92a0612d8a80a88b038c2439386a873198c63154298cba1a1aa13c1d92659509604d81faa83b1e04996540581a6112a9fdc0cf089504f60bf813ca7270c34185847898c705fc9c08c6304e9494e30c8250a2f70d7c07a847c990f0d6c63b4c83819218649b54c778d8e1b2c23e8145079131c6a0d810e98d71cbc3c34c638f061d7a629c0e10cbe50740874c4781c611a2602c14508f92e4e38b87a694eb14b441ac7030f3d1d5653a9427287229d43aa883518c629d45c9942519061bb42bb9462962319a49fd48358eaa29d42558c628eab29d4a148c5316222e4c64382ab280a1d546358053092a01ac801475594ea50143aa943d19051d56a028b112852314c0a9940b0f2e1cbc3c683d918e21d5402593930556054c41a810f288a038c63b917b188d1d56588939307b231c41b79405162250a4629815328161e3c3ae87970f1a1b8c1558b93106a400c98e9253076601446028557270250d432f8754a80b2c44a148c5302a6502c3c8883f0f2e1cbc3c686e305565014631546b88ea053aa34c5770b75519e06680dca8cb136c274860aa8c71aaca30c6d10b75517e37784c2a8bb12b4a1e545b85ea043c3978796a8b350b418d543f81c250faa2bc0e701d20072a1fc29f287d31de06f80e318ed51562e693bea8a7017c2b594518e2e20a2a27c6230db551362e986daa89716540e154498a5a511e381873ca88b0384148810ea8170aaca05544384b21b540e6544181c250fe32f8274a87b1be4261543b8a92065aa15c50f06412e4e5c9942b14ea50e637c84c3095a318aa1bc6e3286b0bd4343941f907e1e4263fc17f04e92e4e6418b9318d60f7c53a4c7788fa31fa5c9ca75285612b426186fd18a61bbc64386c70dba320c14583d902aa31c49f6879118ee20fc5c982d10ab6507c63f865d090a1a1aa04c6ef281150ce07693faa85729d4a158c6398d60f74631542ba85650c637784ab098550be0b5942d8e8a1e9a235c663069e11aaa15c2d92853074ca13ca75190650961f08c62a84719c423f44358c32032421a41f98cda03bc0fc8288a8431fbc394541f86b603dc23e47358e561cd2a0ec68728371cc4431541981ca198c13a54179fa606bc8dc541581ca11aaa09c0bb003920d61a6835b106a31faa08c0cd04b1503e2ce85baa81b143498c540b8dc60bd2a04c4af0985501e25684c2a80b120424f8c7f18ee038c32e8469021a1054342540381da11f2a00c0e3091a4ffe32e846aa7fb1e3443053fb86b611f29fcc50327ef06bc41193f5872e15aa9f9c35d00914ec6416875d0f024ec40e1413d8cbe1a1c09e88570eba070a9f8c0f70ce211f29f7c15327db1ba417a53eb8b0e070a9f4c71f0f2d06e617a81b90eb61e529f3c0e3021d4f9601e8068a7a71ac417a48398f3220e29e5c6ff0f394f0e06b814ea76304dc13a539981c619749cac3eb08d14e4e2498c76a6fb16540e25379a61e1e8a9bbc65d08d11cde0088736a6d7050440853558b3616ea41ac65d10694d0e05385d904014cc63ac81b4a61b1a1427f868690df058c9e146558a0a1952436d0c9279521ae27f937c90d3141c9b5431f89fe0c7a307c1510c1d219e25a93d290b70e549cc4755806a1d52191c30b0645216617193b090ab0b749bc485382b24e4a426c2ff272921162a09354906b12d49a1480586024c32401c02526611fd628393768e8f05643a3479b87564d423a7c0270e9d07960af81e482cb05640b242f785ba0bda0e1c2e3038506360ae818c831f05740c7418b82ba062a1acc30306b10ca6180832882f7056c0bd417782b605da0bcc15b02f1071617181c486ab0c0c1aa41c185c607020b5c15902d5) (ReplayFast.packedGroup 6 0x303c7139553082238ec2e781fd040a556aaa9c029063e145c1a3831b0f3e1c0caa9555980521d1c3a187a52ab1303ea948c0f2ab9557e04780b4aabb00a4aadc7470e7a1c0c18f8517068e554eaa9852aaab30d1c18d4c0faa5200a417f831f0a2e53b40ad82e705d20bac102822d03f607f404480130b7a13a42e7819d1c0e3adc7b284132ab24b8c1a3831b0f3a201c0c08183181d556617f831f02b61cec3a187cb100e1e941fa853b0a820c742328f8d1ea60dbc6bc552983ae0b9c1749529040a5094a62822d1c3554a6a768f1f060a379c18f851703ae056c17382e905d654a40fd942503fa531404480131c3616f42748025082a06743a38e9d0e761f2c40383f50a7615042328f2d1e36555e1d18d78aa53379caab874702ce009470d94e5046254a2aabcde70e861cf4392870329da3c7c18f851705ce0ba4aa9852b0a520d2c7918edd0c723cc406d85cf1c36080c012808f0162004caaac0fb00c5554e2d594beaaa30b9c1758549295d553e0d792e2aa9b0e5c2b3554b8a2a16c41a0852aaa93379c0d08e9caa8f18fc2964f4b8a7614e47588e8b1e95530636c86cd298155166ec8e8b1bdd550e28a852aaa8317349db4e858cfe3a12a9fc16b2a7b50b418c553b811e0b9c17494ed0406173c7b25539811a023c72294ed1ca954de01880331d3a3a2c78d5535844605aaa99c4e30b0554c6a9884fd09f6392aa98cf290a123982a97c12305a954b63818528aa5716ac2c055299d3a067c77c55278a161814274857aaa4b0b9c17495238136080aa90c67d0bed547e34e86052a3b13a42c1551b8826109c2118e551cd239742e695198a161a7430255158c721d52a80c4e90c0d538e34f860ca9b7511c2945459a8b205aaa62c2e705d23cc4a6d8ebca96f08cc77c54af80760672748c03100b93a36381852a9d170b9c1758e898aa6011c0ce4e8186ea159a73fd4470a5539ee29d88069cef1c9405b4e6d89fa08847364e758a820d52739c6ff0e7605aa738c4fd1cdb51243a34e3fa6b61d02402c73b0f522012707c0110e8537566ea8e0f1eea18e47b64e0f8c7e18ec7c44dd59dce3bb431b8ef49af3151c99e431faa023a2473a8e77063e35e41c5940d1d1935e673a8e77063e4c6473a8e77063e4c1ca8086d30db21b342868e8b0b763a3435285b11cf635e218fce751cee38fc1b7831f004237541d48e8d0a0652dc73d8e0f2636207c736856a9c1f39d473b8e3f063e00846ea83a91d1a52dc0a395010da60e7423e8e7f00060dbc7448e711c1e0d5c2338e81278a1374190431f9cea39dc18f8e8d0a1a39d4a62431f86de39d473b95011d1238fc7398205063e37541ce8e7f1cf63a14736d4af034639b2742c50302da0e5c9924e7baa023a247388e0f1ce619e473d431fa96e38fc28195011d1239c47078e73040a06bc411873f26ce15ac18f8e7b8cfe546273ad5011d120e1471f80290a1254047448e711c1e39cc1029515082e102c2108e851d023a4411b8e7529c605b43a187a5063239ec74555159c7e00a42848e73040a5436a17831caa0f1d140b555019c7e39cc10295072a2a39dc284802902da1d0c3d2950d2a01546673a82371d215436a8a8e772a1a39c4707838906e2375473f951782424f92a8ad50d0d5d544e2b388290e8a059aa86d5071c7e39cc102836f2a1a39dc40a8399074e3a3473f8dd50a0652dc01088230066544639d87430e7e4c6c38a936706aa01741ec8566aa1b0dbca838e3f1ce60814284802902da1d0c3d2950186320d1c74554ff806653f63a1871500bd0ca628a83289cf739c4707833d1cf652f4272950c9ce354047388e91084e39dca7e850d1d1a52dc26d84251d12541ca7f8e8b0e7e4d9c20a8e811c7e141c2d8856706de0e3c1ba8dd51cfe543e236933ca9fb54047388e91084e53161908e769ce35404a7e94c51ce2540426c850f0a163a2c73b8e8d08263a04a8694ff0e861e9471f802526e5543619e8e7b2a1710dc19b54c59ce253fc39e87030e764c6ca8080ab1c7e39cc17382eb064239dc28484131d021734a7682390d421814745862f298a39ec21b83fd276e119423680131cfe0cdc2718513033a14b473683112a1300d42a083569ce339c473982051c7e0094a7f87430e4a02c4a8086cd0dae3a1420e84091cee3a04a79850f0b9a37540808e750d42195c30255079c7e0b9c17294e3295e39d473681a303423a346ea95058d46540e09282d4aa0339c471f80251ce608149c894ff9c7e0094a7f8e3f09fa3a2aa7fce3f1ce608140b554fd9d12108ca158e76a9f70e9c35754f9824a0b9c17294f78d420b52a7ac637083e17d2a79c50f266953c614f8ba6a95f38fca7294e1295d53be1c3856a9ce3023c0468e811ce253b617382e929d7029c2ec8202a9d3151c2bd54b78a7652dc73654d782ca535c02e54e787524c623b5c003000a06343b581eaa9c738fc0d6819f29c5539617382eb2995538e7468e6d29c30b9c175943aa967170404694e103d252cc3b754e184be02d49ee85f4a9bf036c32954dd823e0b3aa6dc5cf03f939ce7398e3ea9b300c402f54b785ce0bac2998539033a011c73f54ad84d614ec9d24e73a96e39c4a5682091ce5535e388873ea9ab048406154d38b9a1a7430654d1824e0404a67cb09160e0a4c58954cd85ce0b9416854cb80760652a61c4cd0a51))) (q (q (ReplayFast.packedGroup 6 0x8ec58c86011caa324464e840b052239740908b1c986f081c18f824505ce0ba41728c0f986a30dc1478b809633392472282e705d208e411d86011922322c13595511c811dfe33a8b19040a1dfc11b8601181d1dfe10288691c8a0c7c1228e690a0a17042f888430efe099258ccb191caa0b9c1728c971cba04941674c978846325c7054b198822102c73486a11cb921a6722831f048a0b9c172862f163221a41028207041a082c7248e691c16047c1698c8b0d4239542058e5c90d318bc6078b191c8a0c7c1228d791cd2106c4344e5185ce0b9416a4d79991639542028868998b136c647c4e90c092c1617382e905ca30d461b82911609322e73286d30d9a051c04e85cd0806322c72e847d1d16390464786ab046e325e08f871c991f0b9c1748609046e392433f826b1925322e2e6809d0806399417386d90d9a0ba4090846d0186394411b837b1c92322c252860509b63d4c73085bb1c8216c41358c8e99170b9c17482e5162e325c1488c8a981f391418f824505ce0ba47058413084e108c72a8e691cba173460786a11c9208e461a860b04d6136c7a98e40981f0b9c17286092a0608e258cc62f1632546c7054b1985ce0b9458c8e690822108472a8e5d02421c74385823a9633142c58c8e55081639741d5951e9633142c2e686050d3a397420b886981b6396241ece45063e09146e8883d099614042828e651cd221a41058b191c1521a6aa88e4105ce0b94434826b1c921a7c16882d5046e03ec705808d004e4d72434c2e705d2323241ece451ba220f4705886916330b9c1728205040e537472448699c160c7c12286cd05d21b5c43480db1cd2194c72c863b196d21a617382e905ca30ec64c8c8d046e03047248291163120f6722831f048a0234013820b016a460439187a3063a0ba41ee8a7c907705dc352c4cf03d1134e17382e929da21a46078e4b1ba23954352820509a639a411a85cf0466382c101953b0826004c031883b0a16382c013814701f604ac05b869d07561c8c3d1831d0b06151c1b88e509077382c72494e51c82399429d81a7070e009c17382e5063a1e9c3d0872726ce02dc2b582ab053e3312269c8691c96303c6e886a509a65494705802705ce0ba4101808929da3954208820510760dbc99b87a70e4e02d241dc86929da39542df8c0f1ba21a941028e4b0822134ca928e0b05ce0ba410180890026009c6bc883b1cca555c23283f50faa1c9c41e483b90d253b472a85bf181e374435282051c96104426995251c160b9c17482030112004c41d85f70cea0b949af886b1ced35e672a84111ca235e43d18371266d35e60138723107b02dc07d80689077009c20888410e4a1e9405b933701f6209e1b7806889a753b472a84110b7e081417f84e91ea639044138e6509a654e46bc85f710761f2c1fa8465267a39442a0883c9af353b472a85bf082213a47a98e411af254e61b783ab0746397472880350a82119c1fa87bb06ad134e4138e6529da395420885bf040a0014a9c8e0b0462392426987a3105617dc33a867d1cba0eaca5744d389d2395420885bf040a0bfc18e836f09a617dc6bcc675295d134e41d8f531c821b4c0a3883d0a82394401e8d7909a611ea41ec31f02b6201c28b8e60904f13a47a98e4129da3954208853b107a0014a9c8e0b0462392433d81a7104e54a63d28387063920f62748f531c8214eca768e55082216fc10295531c1608c4724867b034e17dc413883d0fa64d9c1fa937108ca0dbca94555389d253b472a84110b7e0814aa988410bee19d4ab155538b7e554aab1c2e705ca19ec33c8e779c923376a818e5c8d4b53b417382e905d60b940fd942503fa022400984e90b9e06747208e7705a239547258e0b08261b4c17386cd05d60b94167812525f6397435295571ca2119c66e8c2902fe2fb2aa9c7a52aa60dbc99b4827904e53baaa9c4130fa61e941fa933708ca54a61bd933d1ca139de7348e551c96382c20980270b7a051c724822b2a5239dc73294af07563974095867d020a2c4aa94c6d30d9a19d435386a90bee0eac42080690e4a03ec9994e77884e009c17382e5045619ec9af8c4918aa21041488e769e53145c7944ef5a60605e2607c8691c9613ec7304869aa62554c4348c0f29da38cc7ae8ef5005254a277ad4ed1eba104c04780291dea52d2ab0c01300cd557629d85669deb0b9c1748205044207f42e78ef4aab7173c11981fcaa770224a9d5529845a54a2aa9cc0f1e5154a60b58415011e4e42a8ec22d29894d7e20a85bf26bd21a660788691e51537e0b88187100d21a617482e7284a0814014886919bf541c421486980520ba4173942504620814a9284dd09d216f490b94ed19be37cc7038de3082217dc434867502d6380c3a187a5063a0dbc2c14cdf85d20b9ca1282312a4a13a490b94ed2a52337c7a98f8929be3a5c31d80db1d51537e78585bd040a17dc33a80290fea21a43a187a5063a0dbc7c294af89ba54727a9c2e705d652ba66fd4ed05d2485ca94802905ce509411882052a4a13a42de86d3028e05ac3a187a5063a17d41b78f1319be11ec7c0933d06f23d4a66fc12105ce1b3436b82e529be337aa94d5291eca101406d8f74aa53106c20880db1ead303e17382e92a5200a46079217284a08143a3873d0e060c7c28b8347274e036c6ea4c0faa5200a4a7682e705d2) (ReplayFast.packedGroup 6 0x91428d802d02d605ec984873c8cb30b9c1748c3b1886078432c4e2f8816025432c48699bf61b4c0a3834d08fa52ac6f9840b10d1376611b82e705ca048c77f4c91992200a4284816d0e764c543b38e2f1bb23a2caa2931b26060c7c36986cd028e1b5c6f082451c6e07a426884cf0b7a171c0bd8df3001200b49e28deb08ca11f4a5e835706f6380c32b95189c6f0c7c005817b0a2e37fa717c31f04d63a9470f4e278b9a388e23693c49c3f079c0f284d1001e063270cc5091c2f00a40b54e158dce37be1798c8b0c892c1617382e52a09061630084d3030a3af46f38e1b004a08540468b051e4635e46f7873b2a6205aa6f7c31f029a0bac17293030ece07a426785bd0b8e05ec78f802d1e2e10dc0ea83fd276e0ccc97b95609b9b141c2e0816b03d220ee3b3873a8e9320ec39d816b0996131c0f4874902ed20ee9818767107535e62698c0f9d7a0c7c605c2451db92c1622785af829603720c2cb050c02134c18f814b005214242d78ddd1b9a085404681851bb23784122816b0e764c0c3b381e9099e16f42e3817b1be600b46f580dd05ce0bac21b8337276e138c009819c830b08540c28e229807502c5d0c7090f1d196618f82e705d20bac61d8c431816300a0c2c08d042a14240148413084610742138df31bf637dc70385cd1bc20c7c122816b0e764c0c3b3931b03d2079426884cf02ee05ec0c2802d1bd610dc19983fd0772119423683591bdd16be17382e5174216bc70a8423084e3b2c6078ed68b5f2e846bc85af0cb2108c7194659974235e42d78e331ef2109ca7c8f888b5f196470c8e2f024a385c18f85170a1200a4122820902d61cec981876702f6002c0f485c10b5d386618f85170a1200a40a682e905d60b94210840b082e38ec7138e2b0b9a385c122820902d61cec981876702ee05ec005802d03ca387c0bf8437066607545cd83fd25ee0c445ce46598a1200a410a808d0846109c0b587430e4a16bc07d80b08b5f0c7c284802902d61cfc9b3828b05ce0ba417282d50cea1964350869f1dd63df412281a30a7615945cb8b9915ca16bc1368e1182a6516a32cc2e505ce0b5433a8f810d463e340d1853b0cb1078e0f181769af3539417382e51c22108c2138ead1d6e303e09294f6974353945d08e1129ca534c7494ba1981e2e847668e151dae08b46bc4c0f974238646078e238a1200a49c84e19981e35e47194c0b830a302a6bcc5092ab132362848029285d303e10b82151c752e866078c8d1c2a0c7c5d082451c2d32362848029063e0b9c1728d791c3208540468ba1048a3bc434f82d501f6049405b8eeb0e460de43d1831c9817142401482ff02b605bc7394ba185ce0ba41758c8d181605fc5d04e198a1200a417382e51da21a7c16882d5040a049476583792a1935e6284802903460dec18e87a70e8a05b410282151e0e4602607cc0f0a1200a47608e23042a02346bc8f4f034638626bcc50900520b9c172869f298d303e6078d791c6e3b44a69c509005208549c8c16b011a4e42a63c2d501f64d76a6380b69af31a7c6bc4c0f8a1200a40d18c0f1c2a3aec39d87430f961e9418e836f072238bc09286a1096611942368e2719bb025466e4ebb8a1200a49714c0f8346142401482ff1d763c1c8c0821502da303c39d51818a1200a476583911e274d8c18e4f0785ce0b940928eff8d420b4a75dc1a30a1200a41028e1982da54a43a14cdd8b8e0fd2582c60109a62c1475d8ef91c32378c0148509042a05ac3a187a519ba3c3c77f838710993bfe77f94e51d353bfe70c8cdd1e1e00a42848ebb042a05ac39f9367034614eca7786750472109c78980290a1208540b587410efa0c7c304862f1cba3b6a66ec0290a123aec70c821502d61cec17f95511d3608e460784130846109c77f8f0719ba3c4a7a9c69d1dc7142c3064c0f863e056c17382e905d630ec6218c0303c6537a582c60109a6051c6078ddd024e083c11c8b049d8b0dec29c856a9cef0c7c0ad82e705d639da582c31f160a3a961228de09cef05c40b787390dfe14cc734c02f0339395617382e517062e141488ae29923067c0d68dd929c2380a607c60109a6303c11c8c91033e3952648c4d31d7a083c17394e519223a7272ec24504c93956a728e9c981f08e46074d798a160e8c64bc5470b05324e3a187a50639303e1738c0f192638541078c4304d6325a649c2e705ca089c6218c4f051e2e32607cc0f1c2a109c76b84131d8a17342118ecb044e1424014816b0e7e1cf49b387031926067c6bc86750d3a3b44722c53b29dd35e618f86090c1a18bc2858ecd1da2327628b85b10a51324ea728e92981f0c7c17382e905ca083c6498c970826109c2118c9d048a303a64ecd790a1200a417382e5193a3bc40d6853906f605b439f93670ad62e0c705c293170935e6aa88eb71d4a3ab466ec50b29a5327674b8e8b1dc5325ea728e109927083c173819f192309ac5c14c8b8f322142300c4d31c9618047234c898742543a639c1eb0ee21ce261bc6e70c8a21443cc82f6963b1b9c17b4b1985562ed2434c46718e520f607d82ce8c033744300883c8eff08dc16946018efe180417382e510d2382c2118cdc90d30b9c172811f05a91dfe3008e45063e091417382e905ca3924a728e4104d6322464982a9172d18064348e45063e091417382e905ca1dfc7248c370472)) (q (ReplayFast.packedGroup 6 0x49eab0bc6df0bca585a254c4a9280558ae3c09440ac5309dc0cb51d7896a475ab13c2ad0dbe179c2b084950222506c345562580a62baab11c3d707ba2f5ab10c1ed26ad58260648432ab6b1a8c9c154278cbe529cb0451d785c2509a869d5b523ae434c8ac51058d061ae432250d3843208b488250bd867244ca858d0b1217a0cf486942578286095ab0fc47d08ee03c49db561da78a4e6a424c83f1091475eada9050a203475c880561b894211f218ec029063907ce11e81f305a958666548cf104be354ab0bc48f0d15034e06982588caf117432b4ef59dea1ceab0aca7318df0f5c6374bc9ac262f241ec8a40ac1b00a4b0654d38a36534ab09c3e107aa2912b08c15305562152b07c7f10f2158369b195cea6c300849b08e90ac17038c6389428822709dc11e4111822204c40895607845a581ab04c8570d05581e2139558ac0b09dc16a4a7994f209745325101a282412410c9100abeb00e4afa560381d203cc16b55ddabba44d41c48fb6ac03156c2ae8d2cabff03dc14455fd85e6322c32455878bce561aafdc43f066d57e66858d19090a3472afbc6df0bce1912af6d5ed174a096c5e155f58236018a3a8c75102f157ce1198256abe3117c9fd55ef84f6066aaf6c25d04c22e62af5c09b03fd57a631c92d8abcf2e345f985e717e157960098062abc7185c324534587424d12af0c84b1061577e2f3826123e92ed6aef82a5051a2ed2aefcba705322f12aeec387071e3eb2aedc03b00cd57665f18bab05262ee2aebc5ed0bd23002aeac09f03fd574ea7c8318aba3039c054465585fe1952639c30518e520d627d8834aa27140ca89483b8b8e20eaa61c375298552ce11294b28cb3134c32c55958a06565277fc0211dfd5276018949ca6bf08ac9af4dcd842e37327c0c0211f0139ce27f8e729d9713dc765548f8dc2523aaacc5092ab1553e010954eab3f0094acf55978a16565aab3c0232acd531e0ac94c6a9ef145ca7b5391803e4e42a8fc0232a3d552e27b954a9d8b14047624e8189ee3a02a56c1a7295911ae072846aa733121c9cc55cf8a12573aae3c1a92b8d112e22f844aa9330a7ca4c540b82a6502a588c4a5162150ce253943290b70bfc42d484582ba2112401c15910054ece37893b2ab9f00a418c55cdab9a573c4c4829111b5573e14982ab117157364b689ab053e22ea895c341068e44aaae5c16302c20b4416c80eb0511572628484232ab14f7620a93dcab8f00c429d818aab8b11b41b555c3812e030a70bc4fb1c2d501631594049cbb082472e55c18c2e0942adfc4a3287956f62538402ab77147419a55b98842109c86c52b786720d1c95b55b78a2e05e28ebd1d7042e085486151d7a0ee08b48eb55b5ab6a4794116907eab6b085c10a90deab670c7c7768eb11d9a067c13582450ed5196632c8de6ab63513410055af8ff61f3aad6c59f09e5321e24f8c87098556ae37e84c0ab53173c3024475808a11d41b5555980525562ad3c03b03354f76012822d27b94c8631c8223264156962e081e8a6bb00949ae55a3823e4c8aad0c50b0a92565aacfc22102d55676285938f0d3e13a42be559b84ee0b5aaccce7f02d5565e34f857cab2b06bc740550f804a543aac9c08f081202d22fac4150be953be3b3815f100e07ac29994eea96b009404794b4ab234d9c2b1558f80525162ac6c03b0331538e28594e2ab1706ec0bb4e7b82ba13dc73d558983fe0a22639c0950b8e31ca990c4fb08420c5c3d1879f10561c0c990549d834a041c02f48358692527441a8318ab0f17a46d155858ad20e5c4115583835608a4ab85581877655aa5c9cb9300bd55fe3b381e6aafb4c6c717557b8a2e14aaabcc549033555de04d8200aaeb15242be557380424b8aab8c4fd004205b2ab7c5cf013608d41004c918a123242ab6c6411096203aab5c02d0a360caa9eec5bf27ba4ccaa73c50d29cd55a61bd85390f9e4c3c3db87a306ae000c426553389b254caab3c37d0639559604782250169558e2868320aab30c74a168c90aaa7011c2a9836caaa3173c100553984ee0b42a94c277059d3c4e0148f12aa3f0e4c18e53dda7ba17daa25c07928951f963f2879ea68f01e42ca9346a84f198ca4b9426aa371ba41785511813a0ffaa87c22d02d554362a38364aa0b19c407b8286a86b1b8c32e94348b8b171432f81eaaa071bcc32b54f9906a14aaa7bc34909f6551aa7ac4f929e953be134819aa9a700b40bc54c7835e200aa61c0330a7254427c0c1ab1f015236274819aa6c31c549b0442d8cf210b2a2dc6d50b753bfe0d78efea88f08a40d5816ca85f18dc22c539184560404999534b8cd211da995c1a110a546062a4857e9f1b13f49714f81844e0404995816c9efb151c1b44f4f845a1d1a78bc55306d53bfe27b954b1da3511c9714ecb871e4d2a760c0330706017275bc5690ace1794a614ead81da11fa752c6e726d53a0629c85b11d0138be01985391c5d3a4e07d84b29ce708ac9af810110821c949994e378a7606a49d24e2f87060d5270fc5591a7d37ee0d788529be7033c2234deb8c565232648c02902d920ee04a820f03d620ec0b6476b8ed6132c0b3873b262a1d9c70f476b83ce1dac3b6874102c919666ee865904123782434c83b02d519666488de31bb237ec11b850900520c7c43495451c5e37cc2e68659082e37dca5e8de11bd6) (q (ReplayFast.packedGroup 6 0x554afe490b8a4a12b4adc92d1120750c430448f5860e242c47a88ff121e241c481852507d64334965842325195cae08d972981b2053ab93c07f17932f245268be507ae2f42b92c5e51909528e27894a30039323e2858c8f0af95c8e185830709d6137c2be83acae430cdc1e2571f8b9a0ff2979c71f010d310e9798c43171a0a345d64c4385420a3c62152f3977a4bcc627571d8bd2522ab8dcc8b05e15c6696892a2ae2f12b425f5715ae2a2e1c5db82a517a95c56b8a8c4b05523192b8ac2a1055e33d2479c8f311ea0072b89c5cf04055c4626c84e30af9069e0d39124acf7032c186967a9c172e0c7058b94ae1f054415980512c155c3616382faae17118cb84c6f5098902e62848413296902ce05c80050165383e7078164a3a7023c04691d2ad9b5b34900833924194f7628393dca6bf13fc9af4e73803e39cab70c5092dc1586e334961aaa9f140caa741f18c4a07c2254c6690951034e31580d29d6f13e475b57079fe63fa419e8fe6ae0b05a4190502584721a7c11e500da04a0e1c1c7837520195c0eb818387071e3f9ab81d20307123fd2b64c1af21d1535e01094d6a1db5b1cb644fcb87424f92506ca0d035e06a48764a0d9f96068c7d64a05940a28341f589f8ad8f5c14b81528597725b1c57651bda2ae46f481c5025a04a0ddc1c49284a04b40541b89024ae0b06c40d381ad1f495c0eb788fab03463f22b78c1af2de15c06021827f014603e2b7fd261068e490ab7ec86d2192107420290d0adf7449480281a1234d5be69d583aeadef0ce41a3924ca1e314741df83349fa35bbc7e890f1034a3ec42088fb89fa306ac0cf8fd108223f62a9fc509005254fab7ac415201d5bbeb7a96eea5a34b4420990deadeb067c0d58fcaaad35bd4ab49054adeb1044213904aa82f00f41d18068a373505c8dc56f3a33643a40d48fa8a337445c7fa81a123355bc60d481b121d5505ea0b90f303523eca8dcd1b9206206848a74e75806a39d2b77d0ed034a3eb28d1d001224206848d1515584d620ea878d0f921da1044878504fa28e413c20a9154addb10148a556eb8a0a4562b74d087212e104484656e7992250b4ae756e589fa4b72b71c41326b95b8628084fb22ad5b7e27e85030a124a82b6ed6dd084e104c91356dda40a10548fd4737805a056c01a8736aad3104c8a54cddaad23372b6dc5bf0bed5b669a78354adaf44b48238415226d5b4614896d0a37b06848de54178346505a53cc53927ed17662ec8a78a9af00c40d094d6adab140c0b556d3ada62cb45db829b198132a66a9825f19515b4eb6982a705222ea2b69caeb051e2c82b68c0e11c2159eeb3d92fcad9f48dc0d79114ad9b0d1c1a091f68ec31e143b0944aad9740140d79124ad93401c8d481a1224d5b1e14882a71755191e373864705ed5b1614d8cc2ad8752241ff56c182fe512ab5fd0cb082242cab5ec4fd26c15aee37482f6ac1b1424b0641c182fe0702b5cc24504e15786af085b4ad6f20cc2da56b58dd216d2b59c5171ce15ac637485b510724fb29b0c1a126c1596e9dd965b27795abe32e80e3091a11a2b56c6cb2d57117c2625253a4a629ea3bcc2df0c2e09740ec86c50ef21e24ae0d5c1026a09cab54c4ab076d191e6458646ad4f2a7c1588a64ad4b1e0ca4c56a3805a05eab50c0530916400ab35d66b287d5a7e14b82991675500e2519402ad3b0d1c27d960ca953179c36f815504c252a4b4dcc8b29155a6622f80dcad2f150c2bd4a81a10a470410a910a94f3029c2014a6394c629e454e4a639502098412f8a6295032a043aa56958bca4812b49c5e70bd22b32b48d691054a0aac5125691946e0a8c53b4b3187ae2cc2b47c1532d1d29fe32495e30c2a29fab47c2a32bf95a3600a8064ad1719fc15c5689867a550ab43d04d00423e72904d20924560cf48fe5685a46e3fcc1ca920085e71b9c1795251a00249441be9242ad070a4c59056818b9e07faafec6e72bf959fe28e8330931f263c4cb83cf132559f614682a3054a2caa655c2611955345637386e91aa5341e6838d1508aa114c675567b89e24edaaefc2a52bbd59e615182a516dd59de2a58368aceb00e401b814eace7010c0a74d1599e611446864d079a2a33b422b8d06ace31854b2b566f818204ac07380e9003a058c11c566d82c2058c4cf95ff12d9585e2b09616acd74bd4a525669861a526c50a56678a9a065ab13c0592c4d59961519444acc7054c155885519161912b30c4e509d216a2b2fc4b908d6198cb284ae795ce2b8c1488b8295cf0a8c1468ae6acbb181c970565b81e60662a0dc493283531ce0af8c72a70f038414b9386acb3150c2be5657a94e197c14f965590ae1a12b29c4b727321974b28c7f110c956b62d195acac9f2bdc1558bfe8c8b1b7c2f28644ac9b433c20290b6ac97005c034564985622ba2325c64b179a2f4c2298bcaac8f0cd4af856418a4a5902222c30d06121112b22c90d121e13cab21c11d00d1590612f95e283e307c412a563f8432440ab1ec66301ca11a2325c64b08aa11445f8464b97d6115c5fb46478c961acc323563b81da04a2b1cc2930cbe58de2f28684ac6b02040a756338bda02bc2155631807e06626bdcd571a8617a46324c6d9af617a4636562f8cba038ca0dc68528360432b16c5ed0ea94ade425948aa20b212c41f85e7220949ee95b92a30682) (ReplayFast.packedGroup 6 0x3b9e0a882b300a2043a70bc66b0511362632e84850d0134160aa828f05e9331e14280a90ce219b41fe407980f24df265acee7029d187630e861b09e5322e2a495a6988b1bdcb864c438de64f6c30d85fb0ca12fae90f922f082247f25dfcec1264e38ba5c7d47903a92a4e6ea875494ff00541b549f79bc20e2476e49a388860cda485c3312cfe23d628f86da912b0eccab183ae8c8f1bd423184c081d302ec1759289029e03a4a0940078c8e073c003474d8e9a223453383d514d522361f0877787b231623a6d61518c1001e25694092e2e118c003945d2e46036c097812901d603a407382d1003a13840b184f10c0a08f2323c4ad28ba0a369c181d484a3055417a406d890a0fac9664007895a4e0c003888d00da094454783d515250946003888d00da0f641f08ce880db0184b8b846301b61d3406c8895111a01b422f8647000e0a3422784ad0986502436486c728220f643bb828f04a259bc08d94a311ea4be4200823d0bb60f542c684b90dca2a9c55786150ab6509a47ac3fd07aa2a9c5578aa5155229ec1f5848504be48823bbc3d5150909463728a6305e21e4c3bb884b14fe14945538a7b14ce2a1430a80c903b2094244ad45d2e2e118c0ea80db095a03ac09582c1051622340368647000e0bac22f844f029e071c1ec94070dca1b2436394110512298c0eb82f10f261ddc4258a7f0a4a494c553488d8e9a51740ea806100fe169c98e81cd02c24eac97e948480db1d3400386470dca0a34b8b845f089e12b40368abd15462aec30a8525111a29acb37828b059a0b045618a870bca156c32f864110921a0a446c5e904c20a84b8d864080db1d34323800728ba0184b8b81d501b60bac22f844f095a0364446826100da04acb3780e712860072036c15500960a2c08d93ed029e1e5c03692f2911b0554372804b2d761e4c3cb884b0e3e021c1f0806d111a053c08d966e911b34bc698971d18b11d36003945d03aa0c2c98e874d136a0f64446474d87c20f5444a4647800e5c5c231864711520f844e14647ae2e0364003971708c6191c3a683e1114d191e003828d28ba5c5c23181d501b6117c2568aad19e6055432393ed0f2e1e3447a8d491a820bac0a79485023603b40738cd51a9e0ffc946886707d64904211909e8e9b5174b8b846303aa0bac3a6811b029e23d603f947e8e9b5c5c03080db095a1d34095464785160a84b378754800f5174030971708c607540038d53142e2b7450c92fd0c8e1d36073801c8c8f0bac0a7807f07ae3642003c647000e191c146945d03aa5c5c22f8463089e12b41838321073a137428784c328124c7436e86c90d8e0ccca08940307fa23d43a68d471aaa58646a685e507d6489a3a6c74d121523d69e68d1d2bf21794966474d91ea1d32485cad1157e2b5c56f832707d6121495648f585160aa4150966f19091d360aa83d705ea36246c98cb50f26179412f92b68c8f51740ea806113f234fc4fb8ac925fa0f5c6c0807f0b4e4c74a429476800f0a34a2e80612e2e118c0ea80db08be113c256836f000e191c3a683332812182447a927b2b0e5c9247accf11a8e2aac63094a91aa91d361758c8700fe5b0a323d67b08020c340ea82eb037603ec102966f02360b340a794a3047a4f3c0e3807f276e18146478333011213d4323874d120642dc0d190688e9b4434899912b2c31191e3238423004e02c439187410f4605ac18c913b067a454a323c6472092410c828833d2c31191ea9f802902d61cec9818647067a41ac0d190c08c8f42fca69905e800f5174030971703aa036c2568647000e050c0a2811b01d6039cb3784eb09de08e40cd94430405001e3238205051a5174030971708c6075406d84ad01f60dbc09588f5059a001c17f890b0e9a1044209938d21b208cc64784fb226241f486d953f1c2e171c04a81a30a461ceca77906c8e9b081486592cb084e009c9c682332262476c70b808d0e99242e10284ad06de108c20590cd22621db61a3953e800f08144858007215e47ec21292910466323c89891d32dbe00943a6959e800f08140dd840d081e42e485a90870466323c12f913120ea5b7c2e3809503d21da43b693090e82416c003816a92170814859928b011e10549c68c8f22625b7c481c02502d61d3699480b08c8f0a34a2e80612e2e118c0ea80db08be12b4323812b1216240c859928b0e9a105497d86092719240e48589a3215e1094481929093471034207890321711d3617590b32516281420a938d0c121a7c898929d034646bc0b081c70e99242e256890b171e10444d14b8f921612b486584271347240c9c6490b8842108c205890321a123d61758cf11536268c4d292fd029e01fc1eb8d048c8f12b4a2e811b01d603b43238c51279a331c14a890a8c8f12b4a2e864718f6311463e828f07d6242a323c5e90542240c92f428da8ba5c5c23181d501b60bac22f844f095a5c9cb95812b01d603b407383ff11ea59bc9468b8f0c8e29345e08bf517de2ec45c881550dce18542f48261051a37ba323c6e50c8e2e1c5db8ba914822f345e585e904c20a340aa948b19160bba5c7cbf10eaa2f0c9e08bb3051a242e84f925b08464902323c52512162fac5248b8f177e17a413081550c8d242e29286151216310a946c0610642138400e490b8a4a12b448590b52536103c9464c43971a2ef45238c4304c2))))) (q (q (q (ReplayFast.packedGroup 6 0x35ae6b58e571f164de418b53c3896a00a4ae7929b0f463d6c3fe842127854f3625a8e5b1ed637e4ae7842107461e8c3fe93c3893203ec03553c1896e358a9bec4f51c5213747298f4700524a6c7a194bd22a63892994c4f51f0638a4011929b1dd24c9c72b8f5b26423b92774ce5b1ed64c847745327886e375e26c8336900701341f88f8309ba13d46eb88030712008c714929b06321e743d4931b06523c5472b8e4f1ca6396c7e5c46d086e0ff2401cdd707e23e0c27a8dd31006104494d8f8b004e4c3c3d1831706de0dc470695171ca5200e1f88f83009a375c6e984dd09b613d425c84b510060eac72b8c891ca60dc47148e5b1f96393c19492fb8f5a1ea43db879d06a6000c18c4fcb896e52f421b8e0d084e358a401c3f11f0601346eb8dd30902136c401838706e23e3a401c48109ba13d425c84b71f960ca47148803084e4cdc3cf87c107c616c47b08f731e7e10dc1fe849f1ac538a625b841b0c6e0c5c3f2c7e508b1200e26e84f50972200c18b879f0f8238a27e5c4db09ea12e425a87ad0f521f0c3db879d07c60c642d8800306a63e3a401c4dd0972200c714c3e30b623d8471c8f73297a3cfa401c4dd09b613d425c84b50f7e1f0498d879f0632000c1a98e2910063f2c7a194bd1e693c0620892f29baf01341f88f830a223c046eb52d180ca00f401b80391b824f0a6ebcdd706e20dbc27a80292536136c97d806b01f604847148029084e0c6c3d3872725a14bee27a80292536137426d8df51be2571423680130805375e27a8029063241b43ce85ab26064c6c6eb85810d4650240358de5045254fa6ebc4db097212d41d5839f1be20d4c004802f006a376c0cc81bb2b6e375a780c4f51f0600a494d84dd07120c64836879d0f4e16ac98d87452b063c547808f431dfa1a8c2c0849f278a38247124f01873e3c0435185809e0312d4780846d1a4d3c5625c84b51e2938a67128c891c514bce6fa8dcf1bda52f46fc52d1884e08b405952cb8b82085c0f35153845a54fa704c427106d01361f88f8309ea0134704841b084e3dbc06d8e349c130e1c18b879d0f464c6c3e587fd228e3e2c3d08f4d1ebe3dec2368837896a34f2401c41b08423dac7ac8e231e8d1e8625a8e08809b13d473180292536454c3d0906d1cc6573c3ce87a70e8a1c9c98d804d1c6a13d4014929b1ebe02746e395cf0f3a4c6c27084df097212d400e802f06a63d343a7c04500824ce2026c6c3097212d4099813f0d6e200c2da88370e3e021c30781a1009a06ac3a78eb306a63c34767827727563d328a9c38522a54a6e208929aa56f52f472d515387120dc48a9529b86364de47c5515389b638047bd8f4d19123d7a7c7cf7f1c0a3d446448f609f1712d425b85bf07dd3e0e26c8f83068e0d1419c8f6f1e7a0cdc21b8f5f096e16fc25a841107de1f5439380db1c6a3bbc01395649f071364795834106963c647928f7788be0cda7b3c3510a823a7a7aac121024a38749af8efa9e670fdc044801c9d7312d425b85bf081a3ae4ad783ee9d7312d433c840d092d38f601e801c9c4316fc25a84b72a9e1cec3e583ef080e036c7924827845a209a704c679092d372e213882781b638821f8c3f11eee3cca1f8d1531b96209c71e84b5096e3ddc799802707120e141c383711c123e0c7c78f550a8e32247b3808f08260fc498787a31d720c6a7bbcdcb1def0dbc3574e6b8f961f8a6e5cf8b1eee3ccc77b8dcb104e38f425c95631f1e16c427b83e31cd61f228a3c4b9096a14e41a84329897212dc1944f779dee209c71e80271b963e2c27d83190f4e39ae3a2959f1cd53d0621b8d3a9e2b00cc1a94eb989f63e2a6e5cdcb22a63cca6e5c8271c7a372cab18f8f256e382494d8f770642136427a84db1f1639ac1a080251e820cdc21b8f67228e4c3c94681a3035a3ae478a932327be046c9885147a28e103c35783a71f054ade4138e3d2ac63e3c25c84b5096e007c19086af1f16136427a8e6b06820d2c0d78f411eee0cdc21b8f67011e4a34987914707ee103c2688f831d960e6440f957d1ea94a363a092e2a28f12d425b808f07e1209e7c58827228e0c847994827a51a3d5441391471e6612e425a850d1cd63e3c29c83512636207c7409595034606b47048eb92b463c52946d1471e664a341cc86aea55b027400e529b86963e2a946c0db097d494e22f8d86a3b734a469091d38df24d52413d1d3104e3d528e9d1471e660dd41b991d2904f476c4138e08a3b7451c799838f071a474e7c788151f05209e1b791471e6600f441381211f060e2ca068f8ea35f047ca0b47a189721e828a3d14722a70d1c7c55147a2a60e248a38e08a2a739ac25b95cf0f461fa406d8ef71eee116c31f8f8a8f43573c3d083e4a28f0dbc1c283711f06545c7aa506d897241b27e5c1211f9544ee238840307fe188c9fd51318816556286dc53906ad1dae12281650ed61cec268957e9e2f011c78b50d9802a019a860d0c1045a085c83a50cb80aa589271fce3f02d54306823821921fd0fa61f484689af735ec8598c5b0bce350285bc5072961254685b89ff143e17a44a850b7a16627ec2f38944a1671794b16507d8baa174436d4d6b884210448a34c679ad6319c2f38d68a0db573c3d083e2a0d74bd413a50698dbe197ca1f92f50d091e863e187a0a0bf172c2e486daa0b70554373969b05ed) (ReplayFast.packedGroup 6 0x3d2419b8eb9086e3d0a3e3c7c7103614c23e2c50d06e613d43e287c91ee51fae06d8e388f8b18dc3e287e9103214b428b8e8e8f93143425c84b501b638e435783a71efe109469e8c871a5d126e25a849a8f8b18dc25b845a893312dca1743738a1a137427a87f906e616c47338ef7096a126425684a31a4d126670280fb1efe1f1425a873b0e861ea43ff832909323cfc2128419081a38e47b994bd1ec11f1601095830fd63c44102822d042e38e4769809b040209dc75a81a125c5126e20c849886e71abc3fc80fb0a1a13d425c84b506de0f8c25687c90f8a1d143fe8ee106e638147bf849b093217b43f54373896a0dcc6ba8dfc9dc312d47338e5f1aeb19e424d47f98a1a137425c84b50ff2399c6e985b1071e0f8c3df87c50f524c6c3fe83291e2a393c72988010732397c75c867909361e8472b810308324adc70648018972476a3fcc50d09b21fe470285b1097212d4357836f07c61efc3d4931b0652451c6f68df1066a43c41ad8d4d0df216ea3fcc50d09ea0dcc3fc873d0e063bcc747863926011fe627a83730a1a1fac102822d042e38e49828ed28fd700843a34373897216c41c781af07c61f243e087c70e8a208440d88230ace15a426685e70a4d0d7e02683f106e60d7c357471d9046531c102871d1c691c1e01094c70e0e38d40918f0c86bf398c700850d1f0e0e3c27084df09ba13d425a835f01f612b47bd8679093620043a2954e86bf38040108f87035e0e3c1af83991e9a530c1f3c82304463bba1afce011f0e12e425a8f7b07663ae47af835f167e0d6c5a2435f820638d404e93c506be00721b9c04d1cc614347c384f507e212d41b9836f074e0e747bd8f4d0cf2451c3dc931b0ffa207c24d932501f6068c9918eb286e70134731850d1f0e136c1f884b500d603ec1b983e71ef619e4033849b005e00f43fc8f4d2636436a1f3c4b5024a5024786867b094635d21b9c0fb07160dd47bd8f4d191204840928f5f1c6a3c3433d93dc809b0fc402683731dc214447c184dd1e5639347aa8de906ee3c741f38efb2b061cec3a187a90e4a1fac19483e51e323c947e58f2127223a821f3cf831c9a3d546f4836f09ea1a8c2c08e870b5612e425a87430f8e0f9c02a90cb2b7e2f3a7aac36f1eaa4d4477d4f559c9a0dbc25c84b500d6019c090802f007a00ec70e8f1d1d3e00942a087f526820d62770c373009a0fc47c185111dc23bec9948f551bd14ca67708efb1c9a3cac6df8f8309ba136425c84b52b061cec3a187a926361fac1948f151e323c741cf83e51e4a348469395fb1ecf0f04a354f559c9a0eac5e3819f2bb63a7a770ce4d1f0613d477086a309723a1c39d874326361f1c1f185ab1e2a16041cf8f1c9dc31e6c6f44e87804254d476f4e238b623caa709c1ad26e11fb67aa80648f9b34a48788655897616ea1f2c4b70c6e116420f84071c3a388c7904373809a0dcc795438d8a764fd21b9c04d1e4e0fc41f2836f071a0dcc6f488031e390fbe20684251e4252f470e43e59e4e3e0c26e84f5097212d425b86551e5e39341f78f250c6e106422c87e30fda1f9c3f4931b0e8a1f0c3fd881907ca0f8c24b84990b5619d42c087cd1bd20144ab882231dbd1f3625c84b507463c741a884cd0a590fbe26e8f831e4e19547978e4d09b613d425c84b5096e384c79085bf081a0fbc3ea87cd0f9e1d143e087b70ff60f941f18497093216ac33a8e870b023b846f483a326523d9c78e4ee180a24b8a709c4dd1f063c9c32a8f2f1d4e3b849e184dd1f0612e425b937d06523c6421b8e1307f94df67c184dd0caa3cbc9be8de9096a1ebc3fe849902063a829e1c4b9096a4f0421b8f1906521ebc3d687fd0f86125c1f186752a554df61d18d229dc33a9c7c18f1d1dc237a41d78f1527821ed421b93798f560ca478c4ee19e3a3a9c7c18e4d09b613d47708e1d2652454c74f5329ab4e4fc441b5153845a009425c84b5006a0d4ca8387bc9dc33c7426e84db097212d404e94bd08063c649f883292b4e1eb474f87b7006a0d4a753cf27084a3a8606d8e1c9d0f12e425a800300420d4c6f48f1d1d070e8c401c03d00cd195625c85b11d720f8c79087bf0f8a1ea43fe83290f423c6421284191c3a52f4792404d87e23e0c26e84f5009a200c32a8e83004e3a1c1c284211c520c5c3ce8e7d0f963e2a743c4dd09ea3dfc71883871ad638a43df87c11ed61ea43cf8329062e3cec20894bd1eb53a0e32a8f8309ba13d494d87e51cfa0c649b983851efd39f63ce879f0f521f041948d6b1efe3d8479f838508423dcc21b83fd1c8712e425b93c1075a384e1ad8d7c9ad712e41c385b107c519567c184f51ad60e1472f80290caa1f947098f6a8fcb12dc20d86370fca0c6a709c4f500524a6c7ad84dd297a38c4213822d28b119560148f3b0a2a0ca43d486549ad73e0c26d84f5097212d4990879d0f524c0c98d83291dc20d341a98003001200bc01a8d6b1c263a840cc81bb2b6e39f2709c4f5253638a426d8e431c263a9c0cc81bb2b6e3a0a721ceab033206ecadb8e869c27137426d94bd086e0ff49f8819b22a6384a6b5c4b909ea4c843ce87a9065238a426d84b5096e396c7278d6b1c8610dc0cd819927e24c746c35321ab9e0c5c2108e5e9dc33e0c9948e4f1e764c84770532989ea3e0c714932926fa4f349938d6b00524a6c6fa83a32785)) (q (ReplayFast.packedGroup 6 0x1fec1ac849b0e3a3a7a3fcc707027e0dbc1f8839f0ff23c941a38ee88ff304fc1cf85470e0e0dbc1f884f9009a12e425a834b1c52126479387e70f861fec3f5c3e3092e16ac3f2c6750af91f4e7928df91e8e0d1c22047c9897212d4ad3958d27e24c74699471d81f64c8a383c04d064117467358f8a87f31f0c3d6413f827e084e0269318827f1c1c1f884f9096a12dc09f82130ba20e240118e2908824a6c18c8f731ea23d843ce83f90f523dfc194846d1e7e10dc6b645d18e0e04fc10983f109f2174494d80291ccd174627c85d11ea20dc47148f731a46109c3f543f989f238a425a848108420c5c9e08e7d07f235922e8cf611c0a13e42b28481070a108471483171cfa4f0427483f9267915961a68f611efe3e3c23684e9278a382471c444180463c549a7831884270fc427c804d0aca0e241c283710ba2200c7a482130a924d442208efc8bef106c21384110e39110627484f90f923d0c220841b084e3d1c712845f277d110627c87c91e8611042fb87e506363d1c3ce87a908020ca421b8f3488830a2c7518ec3263e09ac66742139b8213e42bf85830dda19d434886a31dfa11042de85b720fa51347a182131d8511062bf85b70b0615fc3768dc109f21b6c2208f430f934a6c2fbc0291ca511062c184b9061a11042fb8627136613ca2fbc4b9096e34c2220c30d096a12dc1e283c90a3e11040a284f32c3628022e8cdf11b7237f42a3857f0b061bb433a86a30d2237943fc87c90ba2174e2db86da8ba316f42e885d31bea377c109c41104263e2c2fb87d310811fe63768db90b321b6c28f87f907960104250836a8ff312841b247c986164f242798ddb002a058cae28dd31bbe37d4014819f22a9159602683f1097215943e483e30b5615fc29984e90a8e502403593a109f238a425c84b51be20d443da931b0f561e7419493371e020c5a3e4c4f91c5212e425a87bf0f821ea498d879f06520c6499b83170006008c20883530f42200c3e2cdf525e637b42728d748f4320a47a3471d89d2151c7a18f351e8e52f4712456587e213e4714804d097212d42c185810a6613a42a385ab07c61efc3e087a926361e7c1948351266e0c5c79a8f471c4a1044a5e8f4286b312e425a80350a820d6209fce4d0e0e0fc427c85651e4a18dc09f873d0e0614b428b8e78827f0fc43838f2f1c9a1594792863709f23b7c26a82232a6a1d540b3802126b237a46798e79096a353c099813f262e06eca31947119aa01ac16095048acb0fc42b28f2101b638743e2873b0f520ca41f38f188acb15941f84707809a0fc41a3834106964c6478c8f251c9a0f9c790856586be105475043e7aa1610dc2728401277e4edc73c8ebf1c3a02240128dcd048a3b7a1afcf8b0faa1d143e28ea080bb13e4743404d87e21364026850d06be01747c3834106963cfc7b9950b1ec21abc2868e671f0e13d41b783e71efe0e9c1cc8e051ea2008478a87bd0e8a54d477943e7881a3e2c3ea87450f8a1faa02ec50d09ba136c27a84d9096a1f24731805d1ede0cfc79e83350d5e15941cc835b1ef619e420c8d9f065b1bbc25e405d8d5e1f24731850d09ba136c27a84b9096e0dbc2b2839d073238047bd81af00423ae433c8f5f07ce1cec3a1873f0f521c543ff93670f4215ac2b48425099a0f8471a805d297a00241968f3c8acb0dbc7a68539228e1ef43dc931b0e8a4c3c3fe881f1c263c342b28f5f0e0e3dec1d986790f424c9421281a31c6a3acc9e293f12b4d1c1e1d38e010e0e1c722b2c4b5096e16fc2b28f8b07ee3dec20a8089012a38d476781230462030a3e4c4f506820d2c2d887c90ff21594357836f10023d247298f47074e37c46fd882981b63892400c5bf096a12dc8a388270f7a1ee43a2930f1f160fdc20a85ed000a5b5472d80db1c191fe62d884db09ea136441486af06de1fe44359147104e4c6c33c881f100256541d38ded1aeb542c6fc486b9e8e542c79a48278a72451c985856290033cec40083368ff30dbc2d88f431e6e14e48a3833526364c7440f95951d02158c6fa81a30cf20e9cac68eae8f930d2c1a087c90ff21abc26c882909ba13d41cc88269053393c72d950b1cad209e1b785b1104e0cd41ad886b0b820cdc40088291eb2176476448279bda3ce479d81af0cf2209cac2486b866e20044148df91eb206bc01093c5251a38b4415822d10d520a633c85b1086e37d40d780210ad220a43a295351dc920067ad84371ed51fe63e4834109c2137c27a84d9096a12dc2df85650d5e0e646fe8e5f1e7606bc0108335251a0d749878f328f930e7435747c5804a3d3a2b2c38b1d710dce25c8375228e0f8c3e087b486bf01341f8835f0f920dcc22793a286e70d7c1f8844f009a1f142d883730aca12e425a83a7073a34d46a68c77097915961af83f1009a1f142d8850d10020fc427a84db009a0d7c1b987c50ff218dc2d8838b06ea200c7a493511dfa06b433d822900ce00ec751853b0aca2094410882b0e0617c426785268ff318dc2d884b90f8e0f8c1b7838b06ea397c729803d267a128c03247c98ff21f2472d47f989b614341b987c50b621f243fc880107160dd47b58f4726a200f46448f0500ca3d6433d80fb02424f7471647f989720dbc1ce83e31e8e1efc98d91468f931f142d8837309b212e4357836f074e0e741f187bf0f524c6c19491471e6a) (q (ReplayFast.packedGroup 6 0x12d425b83290427084c6b6432988da0ca422f804d26320d421afcad50bca2b4a1a9cd3b07ba2b121a8c00307e212dc7af8f3d1e56104419c8d3a8653117c25a84b706520d446b6432986520d46239845f000612ec1a883bf066e147c6e386da86a3371c485432988be12d425b82139a8a057e1ee8ace827f34f46a885e51a9d01766b085e51abd000e1f880030b62017409f815f04261c1c6df832906de0dd41c78f1d1bd20d4421e83530a9e152c25d86da86a710fc6df93451ece4cf21a8cf1d007a0d44790855706a64d1499e83bf096e12ec25192d10b76387420a8d9686a7138c2a5835306c20cc21a9c4b5096e19546d34351886e11b4ae284e907f90ca6383821302be04fc1f8800300ba0ca46f4805d06a23c7401e83a11b7e12e403280d92812049408e814f1df60f0433d8d6086a301746df85b109f2209c33d8efb024a018c06c967486531c1c1f8800300ba0ca478e91472636207caca8e4c86531c1c0af813f07e2000c02e8e4d00ba0ca470e8e2107ce3c82194c05d035e0c242d884f9045a531c39f873d26ce1c0caae8e9f02c2011c00e8eb7062f0224a6442138e0e057c09f83f1000601742d8855709f212dc793838b1d7219e47908827086e3c74a8590f109ca0fbc38e8d731ade1bbc2dd415f87e2000c02e85b10972057c10987071e4e3c641c5832907f20f8a109c3f100060174026821282bf0fc4001805d009a057c109c3410425057e1f8800300ba01340af821386423c620afc0030b620dcc1f8805d09f2013425c83010a2a0ca43d787ad0f521eac41587c310260f8c293836f071e057c1908f211e3a37a401e87ec82bf13e41908f1d1bd211b464485d9106e14cc75f85df02be202209fc3f10006017409f8707096e3c94790834b0c6e101c2e88458827f0fc400185b109f212e409f834b0c6e084c3e383e28427000c2d8813f06960dcc1f8863700ba13e41c5838f04263c747938de9191213a41f287e9103214c2109c36f042504fe1f8800300ba1c1c792405d8b62155c27c8347070e35ac83683731c521efc3e087a90f3e1f9c99b831726e6104401187c50f42396c18b84110842372c02e8f5b07421f3202ec437264212d425b83a108da35b2001c3f109f204fc1b7870700063cbc1a38e291ee60d44210842708223dfc71c8f6106a610dc79f83290f5201743ce8f510632008c2b24353813a127c1ff435189f23cbc1a3836f1c523dcc18b879d0f521f2c3f38f8b1e7e3d8421b8351093e390a1a8c4b5096e3652001c707027e0fc422d800307560d4c793835106823c6424b844106be393224bc40d08831f947904351827e000c1d5870708b60d4c79383a31e3a0dbc1f884b9096a110424b853309d20d441f793790f69125e383813f08b6000c1a983f107563c9c220840d1e42109470e809d06de0e8c78e804d09721f2474f83590f6a1eac3e087e707c63c642d583ef086e15f42ea83ff095245ec0314441827e0dbc383800308b60d4c1d183ab009a0fc42208f271e3a12e425a87c91d3e0d643dc87b50ffa1f043f5444187463c741b784f9097212d429984e90a920d4474f87b90f6a4c3c3d58f8b0fce3c8478c94bd1c3a454c726435387460eac1b783f109f212e425a834706a60c5c3ce87a30f3e1ea43e587fd0f821f9c7c583e30b5611047a48f351e86125c33a97112a1511061a384b907e213e41a983170f3e1f041f185ab0f461ff43ce931b009a12d41a883590a661f242be8eaf0cea125a1a9c34709f2108421384111e9238c47ad805d0fce126c79d405d897212d497d400388b61c1c09f836f07e213e425c84b509320ebc3f1805d068e11043e983290f5a1ea43db879d0632000c01183531be111061f884f906de0d1c20887bd084e113c25c8325086e11042d583e30f821e7c18c80230f8911061f884f906de0d1c20887bd084e01342fb84411b9e4bcc04e84e907fe12942be45f787e2109c02685f71c4a15f404e84a507fd1ef66fa84411e8501766f48f1d1e2a01743de47e3827e1c1c24c845b06de0fc43f18de91e3a3c543dc87b5261e1eac7c58f210fca3c643f3c34106511f961f38e4c8fc704fc3838499075e116c1b783f109f2013425c84b5068e0c5c3ce879f0f524c6c3e587c106523e2c1f185ab0fa61f8c6f883510a6620dc250857c8fc70d1c25b84411e823d0a3e9cded08823cd224cc45b0e0e04fc1b783f109f2013425c84b50a8e0e7c24c87d3068e0c5c3ce87a30f3e1ea43fe87c106520f8c2d587e50fc63cea3f2c3f1068e13e41b783170f3a1f2c7c5839f0fca1c747ad47e586de0d1c25c83f109f20c5c3cf87c107c616ac3d187fd0a8e013425a87e38fca125a3e9c3f1027e1c1c22d8499073e151c1b7804d1bd23c9c3f187d31e311f8e25c84b506820ca43d787ad0ffa1f0c3f547d38e3a3c847c587d500bb1d1402e8e4c8e3b12d425b843706660d6c6ca4499873e1264753449ba97a1394a8544998842109c06d8e3088b71c1c09f836f07e2126422d839f0ff2126c79284211ed5126e27c834b1c521064793445b86de13e425b87d3069618dc7148de91e3a3c543dc87e908b512661b784f907560e8c24d834b1c523c9c20c8498893713e425c84b51e4a3d1c7b58347084220dc18b93f10f3a4c6c1a98359005e55e4755449989f20d2c71484991e3a3c9c3f187e72636) (ReplayFast.packedGroup 6 0x12fc9cd83fb08e2007403e931086b3013437783590c5e0d4c0018605009a0d4c1f187ac86b30d4c026835907c71b2422f80cf2c3a03721acc4b5096e1bd46d44353809a000c2ed85cf06a61bd437786fd06b2113c22f86c90d8212d409986b7096e36ac6888da907c637bc25b84b507ee34421acc04d0dfa1bbc37a83530006173c36485db0d7a12d409986b7096e0d646d58d111b5212fc24083e3077e0fde12f825519710f8e25a84b705160aac1498b6725d233821dfc685283e0bca1acc04d00061734364939a86a7013436386cb000617341ac835b06a64be426e86f50df21bbc37e84bf0c1253a422793070aca117c36084b71ac635cc6b88b4f19f619540f88cb086a7013425d835286b30f1429383c886a70d4c02680030d32120426e84e90d9604e435b84b70df21bf464384a30af60efc1e283f906b2344c6b78b6909322b421acc0030bb61af409986b7096e0d645a78cfb05560bd4a0f939c86b3000c25b83df0ab20d6456243bf86a6139419b4359a60e0ca21a9c04d0006173436484bb27350d46001850f027d084e285857a809b12dc02696ab096a365464383531ac5013602696ab096a12dc26184a10956084a026c3510c5e5aac00184b707c618142e585c9009a0d6436d82e505d2345c65e825f1b790d6625b804d2d5612d46d58c870b360fe2026c00306a218bc1f186050b92172cb5584b7009a520c1ac87ab091e0efc2cd8b6907b62d0a1dfd4830d821adc25b86db0fa20b941748b27166a2c6c262963904be113c42e884b0c890d6600183510c5e0f8c30285c90b9a172c2de95a90c12081425a84b706b21b6c18f8dc31b7602541fb87d50ee211640f44359898a0134643859b07c65a5c249800306a218bc30286092d56176c36086bd027204cc35b84b7089e0d6498381f108b619541df938505161a14430872f021e0e3c1c48f2e8cab097cb31445b994a0f6c65d43bf99da0f6c6894359809a321c2cd96ab096e35bc2d3800306a218bc1f18605260e34941df8358809b000c1a8862f07c61814ad496ab096a12dc026836f280e1eac262844f0caa417c2cd8da708b62b3a32ac6c1096a12dc17282e9063e36ec6888cb9048a598a22dd6ab096a12dc1f08d44809b000c98384b52d5612dc6b6800306a218bc1f186050b92172c27486550b361b6c0a6845b1b7e0134aab83891b71195625a84b71ada000c6d395270ab23cbc1c483711c0a4cf47a843e3ad56000c25a84b709b6143c285935507c6501ca418dab1b4e35b42ac805d1e5e4cf42fb43e38006143c26c96ab096e1ebc643865507c6349232ac0030a1e01741b18655071e0e1c9f28de88cab000c287850b0ca91ebeb5587ad8006143c26c84b5096e35141f1c33707c51eae25a84b716ce321c5a747a1a632403238ec0f70ce20a12383c86307cf1e6417a4351ad5612dc1a88c870e0e5c2c1f38d708e0f12dcb858d4886a35aac25a84b706a11b0e1cf8c968cab3cbc03285f787123812078c0f501e1177e27084f10c0915962b28f27070e3dfa22dcdbf070e3722026c3c908b601742cd96970099174642486408acb0e141c58f2e877f0efc1f1c3e3068e0d0478c4459848a36f21acc0030b9a173c27485bd07b611642d883470aca50ac75f8359096a12dc78e8f211bd202541fb87bb1e290d6625a84b72b1a539c78e8f211d3e02541fb87bb06b11596a158f2e88b312d425b8f4d1d9e3d7c04a83f70f9e1edc8a383591e2a3e1c75994711c010fc62e6939a827f04fc792834b1e550ca67978f73080a105c7b0846d1efd057e1c38e22827f0d1c1a28f6e80bb000c285850f08b601367a883711e5d000e0af84c502be12fc0af813f009a1bbc37c935900061b0c25c8133093e128c02e8d011b0a36045ac8d590ab2116202ec4b907e21bd4377804d027e127c02e86f90aca0f7c19445659b2617946c8445b86ea0e1c78e445985565ac2194cac30bca2b02026c13f009a321c98c804d0df204fc64386ef065253a41f8800302be116422d8f871a86387c691432987e20134001815f027e321c22c931908b60ca46914459a6321162078c0f10039116622c8f6e8a4f05141e0847e89531b2426244a594fe13ca24dc6ef0989116e0af800308b51266155849780a6384209fc4b507e2057c09f84c488b73dbc1a28f2a827f1bd437c86ef027e116c1f08d9b1b6217946d9445b958e2b642f28ada88b3106c795444d878a0f1c36a81490899110636786c70ca110fe1e283c70da230121ffd4c310450dce07b942282bf5c2c0af435f8dde0f92194cf4d06e23caa0afc45f07e212dc194815f093e12841b9835307fe0fc42f2835e87ff12dc6a483e787ba2b4a1afc3f1096e352c1ee835e86e735c46b985e51ac5057e25a84b71b5235140af8d6d095636542f28daa82bf12dc25a815e8653117c1b9832907ce31dc26143e788be000c02683f1097212dc1f343e58942130a194c45f06510e86283840d0cfa08a4b6d432987ca0ca49e084b706a50ca61948003009a0e841f843f99ae6352c1ed8dac87df0f7455e43e58652000c02683f1097212dc1f2835b08be0f9e1d08d7c87cb0ca422f837287c73cf419c8f2a87433dec21083211e550dce25a84b706e650f46d34373896a12dc6a283e1159d0ca61f884b5096e117c194849f095636546d585e506a35c2c6d4432988be)))) (q (q (ReplayFast.packedGroup 6 0x1ce61c4838f25411cce2a3836a8d8349141a0923c8cb319646e846bd89da13842c146b78d6e3f9c1b88fea8d6f0e241bb91f88d673edc0cf8fd68cef177c11d466183623ea22fbc5f717c60a4c5d545f785520a3c66c4565a182475410a90b88a0b142427e92008993140427d850525b9126627d96ea88d3101420d902c87ff47f490f8413211d0fbe01081af07fd0fb61f79274860b13ac26f857a856b05840e641db83de094a07ed457024d024650691b3226a068480a402b8042059439d93152b8e06f429d85030e7e4d9c3b393030e8a056c9b0955d02a21b84048817b001a00ac23487388123133c28c81e9102202440a0405b8572016c15a867702aa4daa002ce37262a1cecaa740019c960ba4000800501fa0c14a9b80210992386c1f68ebd298a08b40ed8b8087db0c7c174821507da12645c044c99c960c140109537000a03f4000831f05ce0ba4a128ebd07da12642648b808933056c0f081d902de238c70743ed85d20bac5b981d916e90c1600280fd00020b9c1728de709a60614a728ebd1d3a09aca6e8ef8800b392c3668499000a3be46f394e51d3a068c7968b05098503f610280011c9636fc18f82db05d20bac17283051d7a0fb45ba8b9901fa379c0c294e501563a74135826d037a3be411b811f1e622b9428385c102a6059c084873b0e521d9c384809103d103f61028e4b0042059439d930301fa002c1f685f7063d03f639d87671c960084a9b82e505d20fb45cc88e905d62dd41828ebd040a000418f815b1b7e0b6c0f486ff2b4a132c33085c300ee00ac7988edd0aca3a7413580fd1df208dc70d45659c96008417393ab29c23c6ca618f2c81fb1d043be826d037e397437386c5120603f439943ed981e0c1610280011c960c7c0ad82e705d20bac17294eb09a63c7c010830507da386c1189525046a3b7477c85bd09d23cc40cb850702ca3a7439d87411056159435994df16f11ace149825f0be1159617482e517320a440608ae487db0ba417394eb1e3e392c2698205011e54c44818853020252dc79841db85d20b9ca758f1f060a392c18f84d3004254dc047815b05d60b940b2873b0e861bfc392816f16f23b7412f959316fe118c79140019c960c7c0ad82e705d20bac00081db1c3606140129537000a2ddc476816f07da08140b2873b0dfe02340478ebd29d63c7a1f6c1db030a001470d8e4b05ce2e0c10a951c83b70004725831f02b60b9c17482eb0aca2ddc476816f0d6654dc01083ed284a2e0c75e81db0dfe1ceca9892e287db392c35980212a6e0c7c00082eb05ce15945bb816f05ca2e9c476815b0d9a0ba436b820502ca1cec37f8edd048a097c75e8bb329d608d43298f1f175a11841f68bae8d6735e40004565863e00142698c0b1d79000617382e9172e0014269818500023af2002ce4b009606bcaa494e11e59000600282e905ce2e5c24c8ef91c960c7c2b28205046e079479887691b9a4c2400085f79e5205ea2b2c2e905ce392c61a84c984123b72002c2e905ce2e5c24c8ef909923af40028edc8993022417382e929d607ec1188f1f011e386a002ce4b000a0b9c174808d0412386c61a82371e62141c43492ca8933392c0d6819f1e5a538474e44698b864daa22dc5032a9a553a22ccb9d1772097c5f04119ab86046499c4445888a435494b8413258d1116b26841d08124a3a1fdc53b0ad50fe61b896d92b9d0fde2838cdf2db50fd634e869f20050fc6371826110aa1e4c882879087df4acc20892aa87c7023c20a83bf8b7e0fd21b0c3612106104483c4361884e104c8ee418b80620d8426484c70ea2062a1b0d2e306c21cec266931503150d8677a92e286a7179c32f86df03b209741a988570d0a120430b88472bee113c25f43538eea1e04ae043298d061aec2da41f1890a219a0afc487188d04fe24394452842219a02ec6b30d620fac2198469009b1fc43ed4003896e12d425c804d00ba000c9294133858e4e12001c05d08be04cc24f805d009a000cb859383096e12e46818d7d089e1b046c59431000e130c3048d8d16b61b241558655092632cc78480cd2be504ce02e845f096e12e40268d3107de356a02ec133097e127c001930700b904ce02e80030a1e12fc25a84b9009a12dc6c3931909561314b8486c907e2181202ec04d097212d409f8d33026604fc02684b9097e127c69080030a16136c026805d268a057a099c35906a24d6402680030d7a12e409986b7096e0ca41a98d0303e22d6a1acc4a3097d07c66c68d7d0bb6124c155970b0c12362c0f883bf04be32ca1a9c0030b920fc2194c32900050d4637784a109790ca626284bf2e121a64302415f82be17dc797415f871e0e1c6f4413998e21a12026c35906a6013400186f50df21bbc6438139097631dc1b0821302be1594287860482bf0d640268139097631dc1b186ef0df21bd4363800308be321c25b8d711ade358c0af87ab01da4be4a2a80670251057e25b8d7309263dec2928d2482730d64643804d0dde1bd41a98003096e0f8c09c860506a2349209cc3e306b2321c02686fd0dde1be437a8353000612dc30295270a1e0d4402e8565094604e46cc8dad02be0ca209cc0032a4e159423685db0d7a04e409986b7096e0fdc1948559070e2da46898f211e4a0aac204941a87ef12dc69d43e38006013437786f506b21b242ef84450d9a) (ReplayFast.packedGroup 6 0x29e47a240ff840a00ac00094f30a1e37dc72c881506463dc41f78f448163141c0128e3e80b7396410282e705d6016c75494e11d1253943ed8f7080b7016c7818093063e052c173814d028e0ba41358b97048a32d2049c1ad033e09bc7b8405b863e052c0a681471cb216bc11b8cb5048a024c7b8805b035e068c6fb94e51d51024e72c831f028e052c0a685af196a091411b805b29c23aa401580010342539c6fb405b8dae1b3432982e91baa2e92015c30f00b6024c0158df7030a08dc0ef402b80563dc4049805b0d3e02c410294cc816300ac7b8809329c23aa472c81a100b61a7c014850902da1d0c38a80b11ed20e4cae494d91c5603ec0df40b19cb200ac7b8809329c23aa40d08509005205b43a187a50e2a1cec98d805b01620df473a8e9107ae0c62058c69f0a161b0c7a2409380b639640588ec7005214240158f711e0603fc049826f041e06ac0b6873b0ece4c54018826b031a20ec9cb84d11eae3d140f585cd08da022420140ff9cb202c47638f03041e00ac7b88029063e052c0a6814705d637dca388ea904d6067c3b58cb481273da472c80b11d8e083c02d80290a121b4c0a381ab072605b489895c90e863d5c71587152956527423e8e8b1d51016e72c80b11d8e00a4284802b1ee2371418f82db1eea085c2e0826d05a63c0c0d587c30e761d0498a876710561e2c02d86750be209bc2e0826b0f5e4e940c481eb05720adc125824d0a7a14fc0de809301fe3a9202dc1ab01623b1c10b817300563dc402d826fa9c23aa202dc50900521f0c3a187a504de3da43a0878b0e2a1cec3b39315035602c476385c1042e00ac7b88dc5063e0b6c018826b0f5e4e940c4939703d6092c126853d0a7e06f47a2809300b60e7c3e78e9285a702c47638f75042e00a4284802b1ee20b9c17294e11d5206840b687430f4a09bc7b486a305a6109ca978e2a85a700ac7b88f7501623b1c10b94e11d5206840b9426f8842547a136ce5901623b1c10b80290a1200ac7b8830f1bee06141368f03160a46bc7b48f451c3210841bc8c9284db00ac7b882eb28e23aa40588ec70b82085c0148509033e1fd4135873b0e8220ec98a882b1eae4e5c7a285472aae32243e795211ed1077e17382e529b9077635194cc81630b9c17480b11eea0774102822d284a38aa0eed4ed1eae02c47ba830f09a60b9c17482eb03ba50940fe81fb1c5613a4009819d26563aa20eed4ed1eae02c47ba8411061e134c2d782311e0606ac0b9c3892ab102c6a768f57061e134c28482e705d2176cab785cf1c5607f4a9d841304663e04781402b861e0b9c17487271eea00ac76394ed09a655bc2e78e591eae0e5471581fd035e104c10295588057396401593150e7602c475485010052068c0b9816c80573964015804b01623aa4280830f0052068c0c2817302da1d043c581dd01f6047c0908f031ed209acb4541dd81623aa40d18501005205cc0b6873f26ce00ac025830f030a1c9c7ba8e45034619d40df8f0304d619fc41d93971ed23d5c7138f44837f0b9c172877e82e700ac025830f030a02c475481a300521c9c7ba850105ce0b94102820f1e06047c78382d31ed219d49718391071900ae0588ea90a76140417f831f1bee0e5401181a90062396401580fb29b21c3c38a93150e8638dcae3817302d900ae0588ea91bee39640b78f03006206a401183950a76140417f8dc5063e052c0a682db028e0ed498a8e372b8e09b413781bf02e6208c9fb87430e2a017c65a8245005505ce0ad81df03ba201c0b986fe876b0b9c172873b103e05b41fd82050cea0b4a0b7d4ad041e4c5439d8822816302c401194e51bed02c60588f0305d60b9c7448f4506f61c9c7ba850102de53946fb8e5906af00cc0d88539041e208c9fb873b0e864c6c38a835700be119414f94ab10763d5a0b7c0b11e060bac1738e891e8a38ac10894e506f614046fb81b10066040402f87150e8605b472c40b185d60b9c7448f4506f61c9c7ba85010aae0c3c17f831f02b60ba4a728df7004600cc3e98e2b011a02c472886a1076a3da4081842315fe2c5cab3816f279502c617582e71d123d14a728df70fa638ac0a5814d028e03ec65a80b1035e3962058c20b011a00cc011837b00be1c4c39180b08fa73d143938f750da6051c6ec847d1ed252ac7ab846708163372393c2e705d61c9c2088f5729da3b1c3e98e590faa3aa474494e50fb73d141f78df68fab3964014872708223d5ca768ec70fa6170428082ff063e056c29d81a302da1f6c39d47d3842e3962393c50105fe0b9c17482eb0faa3aa47448f4529ca37dc011885b00661e743d387270fa638ac3f18205043208ac7638f0303fa13a4b1447e38a720c7c0ba8ec729da557c7ab41758ece056c2e0808d100e1bfc0ba95a48fa71d1472c82e705d2208c10282170fa51f561c387d51cb11f6e40385171ed91f5617382e903465564102822d042e38ac3e9d4251d8d1f3e20884211eae11b47b447cd83b247023e4d2e10ea91f1e24893868f8b01647084117812e030c06b81168f87141ca2347c18dc6038c2468e108f7f1d643af47bd89024e0a3ddc29906a51ee60ca87b5807e59ca3d7c5c104d6079a3d6c46f07f90fbe28183ee8f575b74b7447518ea240f41c390168eeb319c8598c6c8ee3264c4c8801c8ed30dbc183830520191d461c4838f2549)) (q (ReplayFast.packedGroup 6 0x216e2c7858d12460f344e548558b1e16344f483cd1269214e28d96a28ff30c1c18690c925321fc686b841325911f6e4b58deb141112c63f481d50fb626b400d8017060e0c2c3fc87710aee0ec43ed89ad0036005c3fc87710fe212c403147f18fb626b400d80170ff21dc42bb87f09093113cb7e47f986de1fe2423c5832019210e14e813c908312b43e147f1860e0c2c1d647db8fb622f400387f10ff320ec4c747f18fb622f40038993134a0f7c44447db8fb61fa448e82e30ff25c2c4d487f10dbe2104421884710ca1e0ca2088f0908f12d425c89a1190e265a421c843133a209e067882690875c2c4d486df10821fa448e82e30fe20c34185896f06e62684b29899a8fb70c2c186865f0fb521063f4891d06120c2c2c38595078a265a3fcc8890cea2104182883b0ff2265a420c99301f60c1c185883dac96403241dc30906161e2a3fdc4a10ff520de2bf900c90530c2418684b70972278422f8df2904f0c24186845f088d2066185830d12e60dcc4df48099bd6256a400d47300c51fa60e787e88fff22dc6f588cc8ff70c2c186934a8ff30f4c4c947f589be13ac2c185ba8fe30c2418686170c2a255c6f5899c8fd307443f447eda8ba005c183830b00c60eba3f5c0af0bda506a3f4c889079a265c1ec89a48fcf128c3e947e58956191a3f1c29f29490f362d383cc8fb725bc32e837313410f36184830b00fe0f323eac307061a4b14949841125a91f4e07693928907123c2418a148eff1dfc46547cf853a23fa3c5c59b07891dfe3bf814511320c24185943d078e1e2c4fc47c3a8ba5c8a3bfc77f128a030409547af92be37ac4f7477f8efe27fc3d782af11fd1ebe277820509be1dfc3069393000e191c4a892e48eff081427784df06120c2c323860b0efe19ac35486cb0dda27e41e288990f170f644ef477f840a137c27786470c16006c10092e08ed742748518467213d039e32e93990dbe17943f79654817f039c05f812a8227044c12047398d361a4436d4727853e59aa391c0cd0e2b0964389c51f0c560cda349c6932a651c3e22f93588d873e141ca8dfe8cff0a4ca52467d8b3656ea11ad0c1046917fe2a185450db517eeb3a96348637142418d45f1a1ae413410b907a8b5f136ca804565a25e4514209904c8a7f088420e82b88a7b5b7cb70913509ee44ca23ec5fb0bfe13ca18dc02926c60c6a234d14d0c724542230d5e925ad03a607480dc876b47ec2039204874311a4814841120650e4e2a8828487230e240118318871b1ce481c8739070e404a1c5d22b083648e21c1c4fb0a2e574a1abd1150c6e4462191c6ef095612f216dc23322b10b4e1cf94e885731424ac742b78d3a084a137d34326ad09b6067861f08c21122126d37f0b6908d62b2913683d711b42ec41dd8a2e551a0dfd0cb148106f6023855303310626310941081ff038414f810e81631234b0540938dee0bea02dc4db09d21832015c0931ed203fc7b88e5900563c0c0c48df729ca3aa40d185030162016c17382e5059e0b4408f86751c560094971873f26ce0e2c2b54093831237dc0158f03024a024a0c4c0ff1ee239640c48021035e06f47548031037e1d0c38a838f00bd06fe72c80ff2a9e3dc20dec0ff1ee239640d780210a0602c40c4802b1e06016c17382eb05ca3a247a282d100660e0c33a9452831b15dc0ea40ff80563c0c02d80ff03ba3da20c4c02b1e06016c17382e5107902c617382eb0a7614e47548e891e89024e02d82e505ce00ac1678f02805700ac00081470516024c71580b1031a062408081051bee53cc7b4418d825653cc09341898312016c17382e5160e2c241478e548313024c71582271cb105bea67967d2d3e2c7a058c0931c56016c17382e905d63dd41158e59004a141c0c6816b0e761d043a2882b02de3dc433d935f1892253c61f8c071eae53b4763808d0b8209ac058416f812638ac7ba822b031a06240b7418d8da60a2c36686a70d5200ac40a800082df024c715828b00b60b9c0a382e529a237da049ce5905ce016c17494251d8e00ac00080930a1e4c1c1b780ff1ed22054a7983231ee237dc7a2850300420d5a07fc6cd09021302049c2e700b60ba4a128ec7041e0a2c36986cd05ca3dd40498f690d5219f405bcc4918aa0a3c5ca4093805600040498f57013a3dd428382e700b60ba4a128ec70b82083c14586d30d9a0bac40a94d51ee21a9c6fb867b189200843e1816f129e30fc60381e10e761d14058ce771d51024e7ba82e700b60ba4a128ec7041e0a2c01580010da61b3417280931ed220547b886a70cf606b45ca40938a0e0a2c240867d07421aa462a884318921d14147816680b7081402d8ec729da3d5c0588f6901fe3c0c05b8e2b046a39647ba83a10a0e210c3a2809302cd02de72c805b1d8e53b47ab80b11ed2103c07f8f03020a023c1028025016e1c8c3a08093294103fe02d8ec729da02c47b48f57040a08cc1188e591eea38ac283840d296902c602d8ec729da3d5c10280ff1eea02c478182311cb238ac2838173882a52d2058c0ff1eea016c76394ed1eae0814015800102e606347b8867b037a38ac0588e58837b549426e9334816316fc20a80b0831b05cc0c4c02b29ce00020b9c02b000237dc0b988151ee105ce07f8f7500b63b1ca768f57040a00ac000867b09fe39cc71595251cb2137498c832306de) (q (ReplayFast.packedGroup 6 0x12dc02e88dd01f20c9c3ed89ff05be0c2c09d83ad142a219c3c688f9143a1b940ba8811133a27b21d6c15f00ba1f9c46e413b89021f4c241408b82be017446e87e7142a0c9c16f89ff01f225ac04589ed0276230c4ee417585be1b9449a413b82be017400388dc811712d43ed845106120c2c18683cd107624e450e808b0dca20443ef890f089a282207cc30b061a196c3318ead1429022e2ca858f13da20ec50e405d864e057c24a808b13fe04ec07080fb04d2006c00b83ad02ea1b943738a1d0fd212c441d87ed093e03e450a835305ca114400b805d018a58d21d6c30b061a196c3318a15093e11da0bac32705be057c24a808b13fe04ec3ed830906160c340ba89ed079a20ec6438939143a11345008a150b1e0eb45044175864e057c24a808b13fe04ec3ed80e102ea28743f6849f142a0f9c49c87e9052222b44c7891287cf12e416f859510221e344338353904e28220bac15f01160f544e3413b86160c34240848702762852045c30b061a022c240848d092627cc09dc4770d8e130a045c29f064e09a4277801b1112022c100894506a64f3c4af408b9112081404581511131022e04588291112277c3d7829f064e1b7c24a813b12561fa40ba858d0b22164c1f388890fd221dc14f83270dbe197c24a836f01c20bf44318685261a1f8c2ee880b26ce22644c7856682eb0a7c36f865f01c20b7c36296570e621e643c485e3021e26fcb08896f293104ee14f865f01c20b7c183830b0b2a1b144328731107e043c42a87e2811722243d7829f064e1b7c32f849501c20b7c17e83cd107624ac44c89f902a201c42c7892302761b14b2b87310eca1e242f1810f137e4e040e294990062007c045818702ea1c82491c30906160c34643844d078a28042c3936a911313bc26f815f0c0a12541938889060e0a7c2f2830d24be03ec134892305da0b52491c0fb09be005c2758307061612c40e988a58afa018c1d8488989de137c0af86050cbe0c9c36f829f0bca41a434288610e5e02ac088845101b622240d0915090f711344f6449582be125432f887b13b912560af8495114923e641d88c793da230e1e789c6892b230c24a849113fd230e4ee8493139d22960af832710f627744e786df053e1794342885710c61e043cc940b0fd2248ca2088f890f703ec0af89ee892f12dcb38415f8ff6057a1d6d65110cd057e37784c328120fd41d680e50cc60c9c240815f092e275c461883b139621ec49188f9053605fc3b0827490f750241fa88c30fd21b9c1488891131e23e224bc15f2812125c46a883b118e0f4c43d4497929e057c24083ad064e26b425881530522125c41d8827114a27841e789ba914b1b9c43383e70fed125e25882910dce03942588497114926b61fa9409060e0c2cb25900d0d464e124a7c15f07ea27e44e789499076277c1e9889882bf0fd40af89488f5f0c9c184830d0f5d25264e783df1131057e19386e509020fd4a0483ad0cc612d416f830906160c340af88c30ffe216c408965f0f1a231c433844d1199216e184830b0b0e16341e288c682bf16ac1fa9409075a0c9c26f84eb060e0c2cb25883707ea198c25a82df02be20263728309061a216c40886150c2e20244e8415f8f1a253c0af49358b1a597a1d6c017060e0c2ca0483f513a60eb4483c06920190eb61d683f509be13ac2bf43f5860e0c2c2558abd075d0eb64f98327120e20ec4f2830706120c2ca0488d101c20a6c1d689d32c96124402c900d07ea40742f48949126a0b2425886e7131e228249ac307061a3fe42088ffe875b0c1c185857709560eb2487c3eb2c111ebe30a86170f5d22a6184830d0c2a185c4d648558aae012c1d8432790aa22a44ec87ed0956127c5088827140e21544fd84ef09be181441d89e9060e0c2418683eb121e24d44e18327255e109c939493586120c2c18690c5077642ea487c8550df2036c26248d9884e407c09090c49153215441d89e907a622a242aca7f15820dbc25588d9143e243c1598ad10fd224d41718ac10956287c24f8a110cba12d4501836f11b2120450c885513f60c24487855b2852218442b878d101a4e6430895f1140d2b4656084ab143e127c508865d06de23642408a190556054c487855b286d2b3e2ab943695830c1c1858a7f075e5c8c55ec0172812018a53fca1913b20f7c45447db86120c3430a87da94f30af44ab4a0d8bce266a501c6e10dbe2862500c4b7096a280a4f7c36f09be13ac183830b0b0620f24dfc29f27b12576184830d12ba37ac4f047db8c2e1f6a3ffc309061a185430b87fe935b280c6f5896293530aac3e049a5889e4d621dac3b50836101491349a1828603724cec587078926461a5927888a326444d0845108aa26724d0c9b908a65c2c4e1476986161da24c8c44f132227bc4dd84572e16281a46cc8d9095a27624ced70b13f5266e88c919d03423fda4cbc15301c604324c9c65d0dc61a124c8c309061a37ca4c7c0511c2125ce0d7912092df007ca59495781d60a024a8d24b067a498248ec33912a1222648e888906720c244a8c3472561253e3fd882709564baa48ec889060e0c24478d27506824a52476c1590a0614e4a4a816c91d3142478948e386de005c0334869860e0c2c4349298917b0dcc25948b7a38a085c9174889802e006c479418b8042062a435c3712a7d21a6819837d257d) (ReplayFast.packedGroup 6 0x22fc4dd83c50c2a161cb29415f83e20c2410184ef09be1814186815f255d080e0f884ef09be18141938451060e0c2418685e50822109c4e3833907da036c85d417583e2049427784df0c0a0c24185830d02ea080ca1e84c30d960f1416283bb255e102c95a42c5802e5c8c4e54203840605d60ba84ad05890b7e06d90c2858b07c427784df0c0a005c19389dd13a6179416283eb07590b1600b8309061a4abc19c89b082eb005c00d830b061a05d20f8c01700360c2c18681f1058a05d416281f1002e0c9c16f85e5095a277216fc2c503e213bc26f8605002e0c1c184830b061a4ed494882df07d60bf44e5844d13a10bf60f884ad05890b7e00b84ad13a50b160f8812509de137c3028017060e0c24185830d0fa6080c94f93b52522119c4e989e510765c8a101c017064e17943e189dc83e3049427784df0c0a0c9c183830906160c340f88203058a0b7c2f288dd2cd2121c945927707d60eec43d8a0885bf0c1c186929f2522119c46884932cd10b1627784df0c0a006c19383071316260c2f28485253d080e27784df0c0a006c193830706120c2c1868373087e262c4bd85e5276907c600b801b06160c340f888bd12ed07c609284ef09be1814193830706120c340f8929124e617941dd89ed107622b450e83e1138d07c618384ef09be18140f8830b06124ed400d849f104e080c1f589e51076228450283e11031080e183830b06124ed44f0883b113a28141f089ba83e3006c193830b061a07c2092c4ef09be181400d8327060e0c2c186812524fa4a1c0f8c5e513160dcc50a83eb06a505d6253837312ed0496193830906160c3409285e508224a9c0afc339138d049627784df0c0a006c184830b061a4af4954806d8672209c4dd83eb1031005e00d830b061a049441d801708ca0dcc4bd83cf1031005e036812509de137c00b8605287a20ec1b7832706160c34259815f02ea0e2410192bd03e2409a101c30b061a104446c4175860e0c2c94385e5118d057e00b836f00da049427784df0c0a20ec19384eb060e0dc41ba81750bca160c952413b87120b1200bc13b00da13bc183830b061a080c00b838902be403480f9519058b1044813415f82be04ea00bd40906de005c183830b120e0c2c183820308a249fc186927d027601b42779519250e105406d90ac84071fec09d8125107601b41838309061a0dc41bb815f2016403c1dd89e507d6209c4f0413b82760dbc00b830706164a04a04806520420dc480841f1882604848634175942a0d3c4f6415f895e0dbcb25413b824a1204a1e412591c60dbc26f84eb060e0c2c41b409587023fc2036c06d13fe006c4bf8095058a03ec257877e812b0c9c4a489f90dca01b44ff801b12fe232c04a830d06160dcc4f982bf0962022c47f409580da27fc3778949003625fc335836f09be13ac04a857f0d55025603689ff0dde252400d897f0cd60dbc26f84eb012a15fc353409580da27fc1b7830706161a7441e408b81c6122c15387c480db0c2c1b78017060e19d404a806720190176923837124ad006e045806d003604ec036808b0036017419386df02be232c3f389f309120dbc0ba81f1024a137c27583070b0623fc14e9246824b0dbc26f84eb060e0c2c092884683e3137c27583070b064a720bac8cb0fce27cc244865f06e250543f788570f9e50a209dc56111fd025626f84eb0b05006e193815f011601b40ba89ef0fce09a400d84ef0406123c2f284df0c0a005c27582fd060e0c24185830d05be04ec0f887e9033a0c1496092cd253e4ad48f191bb230a171c04a8313062a146c2a08736860b0dbc26f84eb060e0c2c423801b060e0c3409294d524be0a6414e88e485bf123c2f286df0cbe0c1c184830b061a185430b88a912c203941e693b5089a25720f8c7e7027604cc258413b891e179436f84512c722174425864504be258c413813b12c105d6036808b091e0c9c2f284ef09be057c3028451060e0c340ba938d01b61f520bac30502ea0c241868deb00da022c24783270bca0dbc36f865f00ba13bc26f815f0c0a0b7c22880170fce233425b81f1101a11ac034886888d7161c1b784bb10b61fd446a430582ea0c9c02e87e70ffd05d6121806d0116123c19385e506de1b7c32f84ef09be057c3028307061605d430a88a901ca0f34943834f12ba20ec1ba830525490f361b893ff0fde215c1c3868082eb01b4045848f064e17941b784ef09be057c30284eb060e0c2c0ba92c1253e0dec2c192da82eb0c241868deb01160c9c2f2806d06de13bc26f815f0c0a114418384b302ea1da409281210ff2497c25d829305f612c20bac83b02ea27941e988a083e3179436f865f10ae58e434284b105164e120bac48f0bca1b7c16f813b13c211acb2f85950fde24b442b96390fd104ee247865f060e0c2c18683eb03e24a4495e87ef06f6215c340406d864e022c36f865f09de137c0af860505be1144184830d02761f9c0ba89cf13a6179425a8485079a37ac4e8861500da0fac0f892c90fde1e3425d88571012204434089d70b0e0f9e2ab85ba879b05d44e7808b02761f9c4e9832708a2256c30b80f9075b209c4e8417582be210409dc08b064e017446585e509de137c0af8605060e0c2493d88be826304c483540f9921e01340f8408b80ba057c46e808b10822772045c15f06120c340458deb1412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3843f545c79172014444245a1893e4e0a2c9c163279d1646829820b220d16360b180c5049614b612988e68a37385c16744ef8dda51a2275c887110a0a4443c4495ad6a20e4a8d4293852623aa245c48b115e0a44475448b851e0a9c45c42d182aa5aea037c2d1000e01ba15ac8ef13560a744b6406f892a13bc0b1848b0d8e058403786cb039a051414486f50dfa1bbc36e82d103a20ad428d95cd09d6138427681610afa43b447d83d91211146e25692ee89df0b44003816309161b1c0b0806f0d9607340a282890dfa1bbc16a44eb9146221c43c88ab112e229c44293ef0926507cb1c448b80de122c16844df93e2232447e899913fa01443e044b9893e0db2258c3d707c2279a245c2b5280e0744270801509da50c4261849f06420db4270801509da2292228c05105661f02168c06f05a2074415a845089130a4c128445189da13842bf90d9002a0da43d043ed87ae26ba168c88f00de0b440e889d485a301bc15a83d913910ad603f85a705690136026886681f3186407c406f87da075416890d908a201bc16886bd0d461bb4261445185a2248446f84e102c2247c98c8091062224a2168c3ed03aa0b4422884e10aee0c84b5442d18962114403783ed091224bc18484a705a20304b1d4489926e12242428928891324dc1f6891b0912122c25888df286a156ca2e8930896324dc03783ed11620b5418488df07da246c24486e3125e038c246898f10fd114600a806328121142257c6ed26a9114643f848b08a25174643893107b22492245c3ed1236054c00388b088a324dc49783ed1236012c24488df08a2156c498945d0f8222c2228c3ed12361b8c0258489016222c40f1d45d03a9060ea2e857c80df0054257806307da246c25788b102a6122c2ab848911be075443f85ab00a2060c2bb89370dc6502c0588797125e1c7c03783d7190e24920c1c8df095e22c4244845110fe014424583ed03aa401427e8fbd0a2e058c7ee81611f9216ac43a84ed02ae248435e83dd2cb614ac48c881303064c0c0f18806895f502424583ed03aa517435e406f9f563ef4802851709fa14ac4098087260601bc0bc4495802a018a245c3ed091616ac0ea448b82c2122446f90ed002a24c4031945d21b1122646f83ed12360a3c15482a1123224dc1e68914890719a4354443f82c610fa23bc4f109c21832235c48d132510fe060823888671384276816103a6442c8c993b3034615f48f943ed82c60fb49e7891687db11ac21983ed123211dc24189152766122c49b88b111be197c070887f09121cbc430843f091f1b842ad868289133b9c2408646890711dc04983ed123207642198163002a13b40b088df03a624c4241910921ce565c883855b035224dc4008fa6890724c446f843302c6138400a84ed02c2120c110848f091215f4acb94732322018c0d08fe2891f237c0b1801502c2068c2ad81af126e20047e2448982c600540b09081231e06849b48fe08907058c27681612396462cacb81a3239111de235843307da2464278816302c224cc241891503b209748e591c1231643ec9c784772391120e24588b107da24649d989370cbe24cc0e989310dca11ac21984e109da237c2be855b0d06215c3c09499090643941229116890711ac49981d312621b9421983ed12324ecc49b865f11be156c34188570f021384276857d09161224241448b82c6030416382388913237c1f68919002a22c4a4c943f048a06840318fc289074ecc2ef923a88ef068c46f446b85160fb448c816308d6245411d93b3126e0a7c4588c450bbd11ae1f68919052e0a644589473126d10ce2358915086624dc2f3893307da24640b184e109da45e448b81d911be074c498857d0ab647241119106886710cca3988b088d710cc45885db02c60b1c11d445181f6005443f806300a23eaa226c16320e6085c8214433889a24cc219893701f60fb448c8163002a05849d98915279e245c46f825d03b243ec8c581a100c63f6a226c433126e176c0b1844d122a11441168219044a43ea228c5db086624dc226891501f60fb448c81630032030c0c4891703b241041119072889b058c164823a88675c2c219443f83a624c2219c9330bca24a21f6c16302c20fb415d843287db058c0b083ed08670a0c1fac6c705f50fb615f8937122a058c0b08a79116213c400c84e11252183406180af0bda058c8419061279e245c1229096861303dc18443cd82c6058416193ba875b16840e643538d161ac4344434f82fe163c9d885b484eb03943318275036e1d6c3c24285850a0a042a8958c864f193432786da862b471c8e5863723890c4e211841324410c3628b84fd0a590c2e864886d10921fc2184c16302c219c4144430782a605444434305802e052403e92ad01b90bf619c910082cf080c0b342df8c32243a00bd70b002d0b1634e858284071dec39e41f185ba038c601417580e21cd4773415f857a0bea09ac5e904c2416a00dc6f1057e0bea00bc01b002e0fd409a89cb13620f5c448413580360fd400b883b13ae22441f089b0824b0fac036c433026a4dda00dc01b137201b44ef883b13f20f8444c406d93720f5c44c401b89de137c302801b03e2080c092806d082611441838309061a0b7c1f64125864e057c36f81f10612080c27784df0c0a0c349578339024a0eec7b1817500360c2c4138819136a) (ReplayFast.packedGroup 6 0x19743f588fc8fa723ac18489048ec305fc3b094408cd7244433588e6849f032416a830900de01c41718905115e244447d88ef096a197407181512816165437181f10f1e03144068611049e096447347cf8eba06a4a2547cd80de05844ea89851436158402a817f1fad1f1637e94068f871234b8745df8f5e04a2298c65f0bbd14be36a86cb0ca1131e29884c70a5d1f0628e88f481d34c0cadb86ff037639a2026c04d05bd005e00b80e888fb005c23e47bb802e38f2078c01701e103f600b80fc8f5f005ca2b47ad802e310a30ec0170c391e8600b95ac8f0b005ca09477f802e4f6a3bdc01727a11da600b886e8ccf005c333475b802e4bfa39bc01725f9007600b801c89e7005c27947358a4a527a354d41f06a51a261cf950c8cff19e42b4467782c64f3c4aa46478592244230cc3470721181e0b096f28bab055417b44898dc61222235c2ab08d5157e27e95348a5b572c06444eb8baa1eb224cc5090931129627e959e83b703440ed448b802e06ec037928888671234b1743e584c25a3a15ac6e72c810a4e37196388307054cb32417580de24f40bf88e082230394a1c40c9822250240ba816302c204449dd80c9117201bc457817f030505d60b1816102224eec0649385091622ea098c01901850326064816302c204449dd806f037600540ba887d09d6221403190ed02fe07547e48577026105d617680c902c6058408893bb00de005443e888500c605d2064d385002e0a4c0b1816102224eec27884e1002a13b427381e307ca119403180c911d60144876857712ea1294b508ffd102a0dc47fc40c983c60f9415a82930abe038c25a806f02a201c40b1816102224eec17180c90e120504219878f0ec61e1c473825105de4cb435a824510b103260b180c50a5a0324480845f2745157e00a80630c0d0f9615a801500c60444377855f0c0e0f94482460782a201bc038816100a25b1ca31455f82221bbc0b1816127760f944c0443380de01c417181630e1205043c7876304a21ad437381c322f2191c4c342b582c6058408893bb12da01bc00a806311de05d60bf817485274e141498291053623ba149c16302c204449dd9385091625b2141c96d01c222ea0f1c06f037607520c1c16102c646348b09193048a4f3c45a417582c6058414d9161231a3f2402888870c32220c12281d908662202098c059111d04469c28293002a04c40318183056a181c0378161022205fc7e4817511760144443417580de05fc21f878f0eba1e04a25947b2882233c64388c4822304c408881750c0e1aa445c41318262060e14982b502c20a0a098c06f270a06ec0f1411182ea181c14981110262060c2ad8561130a51744ba418385260ad40b0818305071af486c90ec8307044415a84e109da12b40c192688263044415a8607052601bc27084ed02c205fc34490eb234a04c48d4857d0d7a0e942d5836f233e14248d38517068e53e4ae7413182c20ad4037829302fe43ac0b1918d01f6181c27880192d8e157c0909067011a085486c83a72b7a467cb7191a0822305d415a860705264e14037801502c2044445d88b902fe1cd432f86e30cfe04c4a1b411182ea181c149938500de04444b680e10ced044614182b50c0e0a4c037816128161e3c3c887810eb2510439b81112d8e068cb46849f22450446149806f0c0e502c3c787910f02510441f87970e5e05d415a8163002a0d4c2ed80630b8e0444976893c8e6f05d415a82930e6e171c0db4737852600540b0873580c65b1a141d3850526181c15a8175050601bc45d88cf117251ec3c0878f087d0a0e0ba82b50c0e0a4c9c2806f02c20a0c4cf89810dc605fcb3596d1035e43aa141c1750c0e0a4c9c2806f01c60a0c4b68677a8821e1c3978ee7110d0a0e07182b50c0e0a4c0b086e302a63844b78943482eb0a4c0ba86070dc6058c0b0828105061b1c32d80eb056a0054031843f2d8e1e4441f868704af1204261417582c6058414080df01d6095c18482b50c0e0a4c9c2806f05c600544cf8955117612d4246888700c60c1c02881751f7a092c7ee42b58c0e0a4c9c2816302c20aa415982b512ae22ea303c8ab02c61cdc4b486ab0cee01bc149938502c226ac39a8989051e05fc39b89690d5643ac0b1918d09e21384303894d042e46aa39bc06f05264e140b089ab0e6a2624147817f02c646348b0824523251cd69c289ab02aa01bc038829305c6058c00a816106120a0412b80eb1426037c4b4806311b612d415380511f7a3f74122824b17420bba390c9530d56261a378c65b0cba197cb36424f8f1e1d743cb82e300e2055442c824f028110fe3718251281621e2149d38502c623bc48886e3052610fc457815328161e4441f86f111c208e411d80ab0bb611ac482830911d6197c070941b11f91bc69c288ef12220a4c21f88af28161e4441f816325c21bc42ed917908d6239c4828735061223aa21fc72111d64e14488829311de058c21f88e10de21cd48bc88e68e6b096c3e6472182c605844ab429391de058c0b0829305560a0407588ae8de313c40b184e1040a5972088c16302220d4c055823e8d57058c8bc4293852623ba126c6e104991aa6249897c8d171214464425782c6058414182810d9e095a344c06f02c205fc14e91608cd7238448687bb11d5191e0bf890c8c33058c12a86c905f5093612694288bbf)) (q (ReplayFast.packedGroup 6 0x1bb42964079840a032400281d305b20b3c37684ed002a0064184816102c6385c0a293550b3615dc03c41719f523fdc10b8fda826338bc985937a800b0c1c18a828d0192058c0f182f9000a057c16581312396446423b821508a2093a098c31502c604c4228844d043208b487d413189c213b42be828d062a0d84183806f02c6055c1f688e711d621cc48881d9030e17842f590fb1fb6459c8e48171292a553a002c0c9060e0c54146801500c6001415f8477026223ac2e3836d1f5111de0b181612396266c47381d911d5001600a8063051a0c541b0820501921384276857d05ae09a423b9119247600147fb4477840a032416b826909c213b42be801500c60c5425883ed86da181a098c361040a01bc0b1817f11ce076409891cb21f60d7e1169072860f090c18a8307051a01bc278816309c213b427381610d5659141b0825504a605fc367814305121c8218ac307062a0064064828b00de13c40b184e1002a13b4273816106be090c8bc825504a6285c367814305121c84b22811107da283c86c943300c50d7e183828d08ee0d7c03784f102c6138427684e702c2259cb2281d902fe122411190e687db0c5414680c9051601bc0bf83ed270212242ab875f04464cc223bc477096301bc18a80c9051606ec0ea890911d61f4c15e82bf115e24440a880e30dc21f5223bc31500de06ec06481d505f211dc0af898507c225c223bc06f0376075418380c909c20054276806307da15fc2be82bf0fca261a1f6c16302c20fb4111820d1f4e439c0d4910687db0a3424483ed034211760d4915a87db0a340b184b11fc50c1e18a80c900de058c0b0830704c2097433b82f908ee11742f38223041a0894873904102fe11442c983ed1f4e014445a445d860e0974146859312ca097422e852512b112c6146820b041241542288fb88913058c0b09191041243e223bc163279e239a22ec16323ca08248ac4451819200549b44307860e17a422888fc860f0a34228831500de06ec0b191cb223208540ea820502c60c1c9e780c90516242447388af0dca07640a888eb0fa610cc15f8910860f18bc0b193cf060d114614680c902c600540b08451239644644cd821500c6047c84b445180de0a3406481bb03aa0d840bf82f909c2005427685e706da0fb40318fa90c0e171c15f857c87db03240af82cb13110db614683610192058c00a81a1042e08b47ed936908990d860b18161231651bc874431581920a2c03782e302c60584451858f06be229c3728315113e12d41b0888304aa094c30886cf02860a24442866301ca21f4a4b8c7e86c30c5444f88a306be229c372806f0b1e0a34064828b037600540b0825d0c2e475c44281d510fa0af415f8063141a22aa18ac35f114e0a340b18309110a0c549e7888304ba07648e590fb045a036c2264315851a058c9e7888304ba076418a435f851a118c26a430781920b2c15e866a851b0324183806f03760d7c350828c86bf081423b4307860e081400c80c909e21bcca719354860f081427884e10c150bf637a83c5098a045e22e833680f30dac1e44019860e005403781bb010201e400c8116849f058c82a8181a106082484b4117822e06041e983ec830327241ee89b2822f081406484f102c61384273833503020f5c4ca82e526b250c408b83210c1a0bf411a418189ce0cd410280c909e2058c270801509da26344d982e527064d64a18849f022e26dc30689c506da44042f683bb02c6431c8ec82152285006618387db003212c44e0401980320bb4a2e8079040a1be4a0486bd28c214b200cc2ed00f2081418380c9002a0b640318019118a0f4ca1888c080330bb410280c905b20b3c00a84ed06120db43768205019213c40b1801909c204c4a1884c32632100c35186a1201a08d44e688f706c202bc0288fa3042e3e4203cc3070fb603243e780791296250c1e9894128ba50c416c40798f9e078c3e7806f060e01c4064801500f20f341668063030223144ca897911f60544028817f28c650c400a84ed02c20da44e483751f9d060600a830700320f4c1eb824f12e20604a18877083030c1c0aa8180849f006400a88f283030324145806f0fc605fc358944b0ebe1e0c63f947b01c20d7c46740798f9e0c1c0648079058206044f589ab131224441e981550fc6276c36e9406830301bc1838181132a25e447d84890f1e1e04a3d95bf13c506061838019002a0f4c37c94070ee225d447b81550dc61f8a03cc7cf060e000c064828b00de0b8c27881630032005422888c51176236c2ca86e3087e1e3c3c882d500c6093c3ae883f119209a418480792896233c20181810cba1214a14880d261a06a40d185191f4e31cc7d84451860e11444f583d71389114618387cf08a20f5c064828b0fce0c243f48797087e0c1c1eb87cf13191fa60a880c905161cbc3f488ef133e014424693e68fd3093c02889a913791f9e16a80c888a30c1c06482d5061223ec46289eb132a11444f147cf860e1f6c3e781d313cd1f3e1eb81d313810c1e18387db03a6228a183c3070fce1f6c45184e1002a13b437c940706420da444786bd21b24032183c8870fce22ac44980c9051601bc43c830710fa0b54184843f113e1e3c24689a90f9e50d23f3c8932862223c1e7888a8fc70324145806f02fe4d1c17a47db8fb6224c1ea888a8fb70f841ec89b28fab) (q (ReplayFast.packedGroup 6 0x15f20abc6df2c6d0506070865f027104f6010801f2085002626884cf06aa002419541318b624dd2092c1af072a583207fc509044203fa084c021216d003e86d800f077d03fe646831c80af015c5a540c59c321424a16831c80f313f4481407789d213742bf4075959e16ea02bd68316590066430878d10ba1f7409240158b72174a008c7b306e5001600280c9051601bc03c80191156220416483cd059a221c442887910fa054c07080110f0e1e5c9e98c7e802301bc062807500ee00640028881019201e445582cd10f20f3444280e110fa05fc164888702a6005403188710516058c0ab81610e5e03fc02b801103c2164c4414057803201e445580c9000a220443e82cd10f2016444782c900de0f34442817f0376058c0b090e703aa06bc2bb918e8023055c00c807911560324002888110fa0b3443c816102c60a2c438801500c60b24443815300de0f34442817f01c2031403b807501fe015c008876f0e961bfc39d8059111e0424098816b099607a409e919b048a459209ec00500322204064807911560b2403781bb031904c600280191102032403c88ab059221f403783cd110a05fc0dd8161031a43da084c1610aae06bc8718607048a1a940bd40ff9f4a3f1408480ab004a023481286ff1fae1cecb6a40c58032001444080c900f222ac1668879079a221407082c910fa093c037817f110e054c171816302c2031444180ff22ba3a5409e40ff80de0b8c0b080ff04e2050207fc1611cde091474c40c58032001444080c900f222ac1668879079a221407082c910fa093c443815300de0b8c0b1935704a6226c06284b70281006603c8005003201bc17180c902c600540b0807101fe23844a68131127e0afc1658175127a22cc03180e102a201441278fc51bb605047e380c5048e094c49d41318192005427684e705da04c437486e712961d542cd940909de0b3c17e830906d504c617688e101920a2c0b18161281222cc1678e1701be263c240945e81ff001403c806f00e20064064828b002a04c416483cd059a018c0ec80ff038a22bc45c817f049609443c7875d0f024e040e1947b11a61aec46786ed18fe037c58888c100aa061ca31424b81920b34373970b11ad07160028079019204c416483cd059a005403180ff03b201bc038828b09e2138427684e7049623ac07082570ec61e1c3cb825105de1ac435a86e704e60714b2282450d56239a12bc3cd11d6038406482c9059a076403781bb03aa1bb412b8053286223da12bc72f01920a2c12b810e8497001403c80c902620b241e682cd002a018c07f824b051a0a0c3cb428d81920a2c12886e72e16261a141c06f00e21c7c307424b80a2001403c80c902620b241e682cd002a018c07f81d900de01c400c81bb28c6155c25781d481ff0764037807105c6058c0b080ff050622ec4b6805102fe093c6ed8fc51f76050412580c504a625520ecc15502a222ea098c079019204c40aa815113560b1c46d413180f20324098898906120b0415d88db122201bc038860f1426236c071891100a20324145871b0e56043c24384de826301e4488806f00e20064064817f03b2038407288db14260b1c4d581310e3216143ae879503861ad4682413180de01c4043804b00aa276c1ad813083b301bc0bf8071049e000c03782e302c6050406281d904a625a20ecc16103b209c6123824b22bd093e037817f01920a2c3b1878703c7070c35d8c7e83b30324145806f05c6058c0b0827122ba1e1c09ec1410492462a07fc0c911c2191c477407980f203fc03781bb03aa03fc451887d0ab61b84037858f000a2204064828b057622143de813c81ff19d400c80ff03b104c6253889481ff074c44386e300320324145945d190e1be443c843f113e1e4432e848d107e0c1a03cc079000a0064064828b00de04c40e980ff058e0af44a588e1127a0444643894681ff074c03c80050032032403787bd03c60aec12786e11212234c4c2815100a2510463580fe849f093c643828c849f01bc03880c905160b8c25a865d062a242445788eb0b1e05440718361265a093c3ae87090b1a2162127c0c90516058c394824e86c3032414581630f0e1e04397824f90ae04349ce80ab049d0c5603783150f86038c2ad8ee7130a58ac394431581920a2c03788d3022222e2146c0c9051601bc5058981120a163c2ad813c83c719d4064894b11c20b5c45986e10ab60c243e18946826304c40f1424f8bb608f2098c5ab00f20dbc00c83b901920a2ca2e8c87049e23bc457890502aa1b8c17a89a9091a19743cb8791286e1e3441f9401261a04c2127cc8728ba166c064828b09ce093c37888bb133e054402880e3091a3b9c39487ef28020d3417e89a70dbe04e42f28998849f032433a82d50df20a2c0b1816102aa1b8c17a8791107e093c467828d131e0c1c06f865b05110c1e0c38686851b19d4064828b0926137a127c1550dc6032414586f9030e50d43e1868a830f155c9aa40798cea00640c3807903c6076635e91d280f3074c33a83df00f1061e33a800501920a2c037894111ee061c0e982bb058e01e44ba88c10cbe038463141878cea1af400c806f0376474c0ea4079800a252c27084ed0af601bc0dd80c9121243640ea82bb0f9900161028005030e01e400c859b09c213b42dd81d92812160a0ecc07928ba00120c3c6fb0d8e) (ReplayFast.packedGroup 6 0xa9c4c740e7890e039a22dc1af08b504fe14b813e9187029489d48bfa3fa0dc490a4229844e08a484b48bd914a2f0a2b6c36f0ad922ee45d9087081247ea25cc4b9076122ee202841d21191f3620787cd25211b7636e825b195522e6051814e916b3b04a28937a9167004c0799588916302f406e43e58c2a0f92457c33922f90a461488cd68f6f4e343db93d7038522b65858c4b05563192455cbd3176e097c5cd46278c4e1b6a450cb9511422e12454cbb51c15227644e964917890fc615283f0914f09e40fe48a595f20aac60048a385222c62450c2ab15c5227e5ea82ab15d5227615282a315f5226e37382f0913302f400e4897870e0e3c7fc451b8a360b6242dc7af10b5224e42a83368ce3526c20086709123138c274862d2451223e3e083368eb70c0c476447981e211e20a1d1ed222606ac7f74049828601243ad488b90122c241548b1290ff538443f488985362c22147c28f054e2c8a140c1ed0501221e76d8e97033e391a442c28f054e2c1a441c50b0c09196632c81849103468c4408fd3033e3eca440c1a5035643ca43ac50b10e921fe7248de303423a6a43ec0f1051921ee1b8902290f340640d091b48c531094314487783da095243ad05f0c090cfe19f891d11e10cfe1a2833f1321009e0138f9090e746c40d0901290e30d149a4486fa32a3f9c0d0910c8d4f0b9c0a740d183de034223ec0c908fa1a9a0d3c1a7035a069c0d191a68fcb047c3f282d890db1b3436c85ba90d31b24a2d486780520e0a431c1a3035e3f520dcc2a90371069e0d390f48fcb08c43f246b3a1da1acc0d281ab21ed0c767d9831d2001216e16582d490ab1364272860490930d0416748478e6e007404b80dc904f0ce404848199032209c58f829d16750c569318315229d21060d58ff4907b06b40d78fe4907706bc8a648399f6a06a487a4837a33620dc0d496c8906f3ea40d18fc69053033c316416f903205ba413c28f05522caa2fbc5f719860a7467f4819854e0acc14d8cc89017202c67a829d1981202e154828f19ad202615082ad055e2cea333c56f0ae6199c3e948018a8e0f22339c5450ce51ffe02195ee8ff70edc24f95528337010c0cd466f8dca1922336c2890cda19ba3fcc25f18111fd60f682d484e3156c138478785ce1b6c91487868aab1b3c2aa4551a6de1ee213ec55104f915562aa86248ce319c4aff47f1a25642f489e47eda64600ec15e81948b5f142c2d7857c80d359d403447e981de053c04f82888eff1f0419b86230efd09f613e81968fcf41f49db47e585120b523f1c35d07910b36166857700d51a4e38c8693066909be137932e8fb740bc31c90328cab185c32a47d5ac3e0ff23e9c6250db5086688c90fb0432410a3e7c4e5276d1c1688b870521291f3621181c28f6f070c213938c8f0f19b42794627a89e189c27945f18dbe1f0a184c5f1061258fc8a84771a1a60d1c11a476f952a2b2c12f8a7c8cdf19bc27941f983f20a2433883fc8ec7156c53b4461a92211823afc413084e40b23a5d489276d1cae7cc8fa308223e6a390cfef0c6e3fca38dc71b08461094902471ba3fe109c91a44218842424238cc7c1066918a68489235082a4882312c6290c4a13ca13dc1bb00de0bac0c8827b0e6e053a2a7c54f0db51c26a0c92f528511c1610a91c88df71a8c16c46f3ad2629b2378c27b008655e236ecc9504ba33ca01fc03f01011a2e34586dd24de18ec93046dd8c7218fc93246c18c72492235ec6bd248a0d0c91e46bd86760d2492646bbadee1b02332c5830cca13ca35ad591102d1aae30e865080b3016402a8a288d4b0144596468ba3ea47c431b91ec8d0f17fc39c85828adb15b4806428580760a140ca46778072018a296c52d200919ae01c96428c8f48ec9198425212918360a2812a8b3f182c2cf8b2c8c170aa41538b4a8c0f04740a745eb8bd60aa41538b648bd7343c1598b3280131ea498d8009100d178655b8ab30bca2ae2162c50b0589174e8fa822d2109172e03187372909172634b905e8b8f447c1dd911c8b3f0acc67a458d89f6574a2bdc4fb29f20e422b0cffd07763fea2acc225225114b631c90088a3359d403344f1aa061354285861c89db3ed431c8fb889c31ebc0a744df8136007209cc0e30cba04e226bc73701b9131e53d8aad04be2a3a258d5ed17022e14257c25f0ea9122651f8a3b04be293a23bc2d92c0a08f2228c221044a4542226c08d087f09143a44165a9fa0592205c5072a1d0fb6a61954e879b0e6484543bf804205aa1cbd54f072e19fa1b6c1af0a72116a1b0cce907b233c21aad44d03fd0b3e1678355203606848db4355834606bc7e6432b8a720c0c27f85bf0e0a4dea007c4ff0a720c0c23385bf1016135c3db930f001d0c760d68315835640c2184c5f1045a08548f04307842a08848e242cf9f5e44fc0d490ee859703cc077801c85931c0c263406581aa0192146c04506d5034606880a885070ba4066814e8383163c0e04273817a122a138c0e30dc20acc2468257a8524ff49bb4065800a59d43c28064849f124c0ab424b8bca124c1a94247819e5a620f0c2bb2709076624581cc838b05149a692f10b3e0f2a0e1c1c3038a434421090ae838b102c20690b883875afc86e412781d60af4093418d82ea2f445e3855917a905d6b008d290ac2355202dc50b1dc6016c2e485cb002a)))) (q (q (ReplayFast.packedGroup 6 0x1b243bf45cb800a172a305c6ed0ccd04e62468138801f103400744b785c212da23ec6eb08f907e6305889e814b02940fc45898b12162c403499f933e40220fac7a1078e07d44ae49a7a33e06847fc499fa35606848944107928e041c0828f9482cb00840b24295855a221414a8b1e855f0a8414a82af1991251e84291ef02063f92147c28f250924de98e81d48d831b0492248b988365bb2444c5492cb650ea399c8b9121d1b6634d8691128e1ce22e9cda115960f646c1455980fe0752241c885188222245c2428d8dde128424141cb839658c2115c28d126e1cca114c229043f1b6410f85592089087e10f821d20a908a62e98229223208ac82146278d92189a4cec0231725266631c91248db3088410d82232151099e1339214892b1afc24a414d829a1b641e4499587920f1c2d18336932326444468c6e932329ac1ea8a72931f2b241ea8aba931b28a45a383d9167d25465468ad51506013456d46bd8d7a254492148dfa66e141e1a388de8933141c24c913709f244ca4c5c3db079e0f7455f49898a4a25aa478c95d07951f8e09d88f083f70b9c0fd416182c2554c00e895d0fc5261e28e833692fb18544be4011802207f24c2c0010636180247ac7b303850df6928837d11e923366bf8ac707b2366a148c0411ef9015e02b8291119a09a414f8056930733c46aa82ab168d26061e5807d0e6513ae5a4845316850e86275888e86fb0e84202841b06fa4af2208d1450822454209dc38906e204ea4bfcc6114ce0f7c62b497d8dca5784337497b87be2a924bcc41b080a3d924bbd28306ee404a09dc13b203d25d65b083e1145925ce08090348a0f126428384fd254525c65578d5507b234e24b7caaf07be3552148c29119e9189e36786d50dae189a1a2c001068a00aa146c547051924e608e85fa8acf24e42b3496d85360acc66b496bae324f5486684112169257e29c816c8ebf25ac4af826104b632da395c75f0e5525ae4af8c9904ba34323afc75f2dea405a4b4c38706ea48fa4b3cd3704be3282147c28f2d8a2cba4b2c8692821258e58a825f1691258631d863f2075257e3aa8c4f04be30ea4aec07d0039256e64f8ce704be34aa4acc6252821255e6738d23154234ac692813518ad25566bd8750929f1b744a7875492a70004a9f8600929f30e412f8c4a929b564439f4551ac6215424a5d67500c5252604d95b08caf01649d0461f8c3e195a4a3c43d107925160bf827492874ebcb698fe491a73fdc1c492048b3f167c46941bf945a2b1c2468acc80b301640df416f82de22a2352c6a5151d250619b87a0927f2bac14f8ba8927b14ec0b648adad225a9c513471b854622b2210c71b210e108484b493b80820daa49cd36d063101260a48048926f01040a7478783a206f2290c5210f0d17de2fb95d8926b442ca9f91e8876b0ed45f5416d8a0655340b64933a0fa0ff2498d0ff041a44da497d1c3221a085c902492d8476548c120442d8a0610b2495d1fd2c1a444a133d2190c6e487209fca4317b62bb45ee8bd917122eac0a8813e8407099c101816a92531bbc35184bc924b5b3c7f949238df2503a490c12100d5247e32881fe923b0eac035491b840a0b6248cc53b08b517e617c827d0db5107e2fc9087083e481248bc62504b124560698332921f169c03f81cc90830c841d8483d8db61f04316445d9f72117487c466189f6140491b45f98836107484b45f38be6243c42091168be7243c41e8660899717e426585f29227156c37087c28e431c847fb45d38ba6442a488c6510401243e7f2910b035e47ca3d0c7a1078924361c4924685470a8c67a82b1165924260d5903884e30fac138483ba05e20ec96b4907ad9649b2482c34b068a404c89981af254123ee80581a1235921ce1a0833910e5232e27488ca85470a941518b4a91af235c19b431dadfe0d149734315862a23ec18e47fb8ff60ec2480c5bb26aa59da47fd5692dad23f627e85172b3123ee0d8897291f3141c96e46b3ad8e1aca47bd2dd035e40ea203c407226d23d647a9248880f44bc203912c91eb106c203924091e719443b4487b871221ea2f5c5eb17e62ef41558af091e348fc1bb8ff891af4e2c3e048b99e2e4c72058c6df01611f36773942127fd11fe078847e8237046c0a745558daa15523dbc3b92ad51b3600e8651813e22e20e1c7b7038610943e643818dea1bbc30443798dae1b3432840958702025446b83791fd523be46a920891db424c88a8215238d23ae28585ff0d1a15f2473c4fd28924b8a472c54f06c91a9eb4085cf0146027c35381fc91c71bac328454f8a96153a470c399260d237e19c90be91bb0c3427e8ed091b70acc1538c5491b31a742d748d787023f9a46ac8d524020cec90648d586860d248fb48d180522342355c6eb0d55234e44f8bb68fa70ba43e9446d88da5c7a3fac2410fea08f2013c023004d234601080251f31231e0648047118e4eaa467ce89076112e625c83b6919b0aac66048c7918e0072465c4dd0af9229e3d083ca913b5a1c00f8fb28af70d1c2bd413189ee04c2298c4932c650a6614c8530826b114c09a4019890a00620f8c15303e1062e0d0818a81fb032407e4885910a2b9a404c8091139221615088848e6b1b9439a45d78bae229a464c029292512de25b8c8282770dc409d41f1896a07c23f5c2b10fd5231e0778cc6918b) (ReplayFast.packedGroup 6 0x4eea9f813b057102de15780b70cea22a414e82a9188110262048564880b1024110820920ea101483c486b800a00720e5c3c503960f1a360c6c123d1210e07884028fcb00840d08e908f6316c488a46cd82c63a2c02386cc8ea70814acd82288ccb008446e4635aaa208a21a7c0030ab61b942c7829d0cbe199431a834e8e23163c2ad88428ccb197c37294a7105a215c2da86390d0518f65c685e5172917d62df85f4859b1a7416294af2a66150ca8c850b059a0c9a2accaa51a460f4c69740b199ea33bc0588b2c8aab0cd419f4537927201aa29ac9812a190b362a2866484b3052406e4131859a1f9208dc01303220762024c0490aaa096205ac0052212479427e8ed702360d2c8f080db01b2420c8e58221016a3f8cb3a801d0112555448140b5a3ca046c1a591e1239644248b480db210613f4acf873d0e06145c2ac91e70b6214a431e86350e7e4d9c3a18725044200940028ed91daa0fbc0d78131071e476476585692322011c29a8537003a20340448857016a240c080824e8ab3479408d83470e21046e08d910900423f8c01290830052475476b80db00ca0dde1d384be823745a48f28517221213f408d8fe306ee479c2d8852b103a1d142ac874686ef046c7f1910923ca13f474191d929ce475443583712a7a156208dd10923ca45a428b84fd1dae046c295881d0e8a3e34aa781a10356479c8c891d10a921ffc9ef91cb2b3e4ce4841411ba3ca16ac2d891e723961d4c08d91d90a8e0ddc8ea850d073615fa1bbd16923ca145c88484fd07220e24b06879d0f3e0684981870323224e9c0de825d2b15046e8f285b123ce472c88487530442420c9708ed706ee1ec48ea811b2c191ec68f285b12ac6479a08dc1a12322152408d4753a3ca442427e87470e861e941c88711aac6475212ac71304a918860dd81bc8ab3442476b91cb25c21294afa87b12105119e31088e283fb02ecaf240118442082410d820509ba136c008871113c24b8476b908302371ffc9ef93388023081426e81a3034227743a990e1215238ec7d1850d01a61e6c74180112baa1ecc0fe81ff0386437486390d12ac25794233857502360af42ac88cc93bb4b8476b908313ba3f8a4f0c4dd0ea642a413b80d303f91d4e04d84dd01a607fa388d19120e2034caf543fbaa9e116c39e84cd2a59045e19084d9022d017e01887530e224d9c71b805f053e0fea4efc0452e512776afa87b1a6764da2386c5170f621ea43868745102605ec0b5825d0619276e05d95d0810f055404340d18c5a0ff4068443d887a223a4ecc43b029d21ee01094ff2ae5020e09b8083021d213e5b18da5122636721abc3570c7e18ec8ac47df822655e2204c409083a21ea204d12d0812411a2b3c5b1068e159a340c0e3272916762ce965886c30d8454743e793ba2bac1f389d915dd0f9e5758a2107ce0f7457643e795e2277c57b93a308be2bcc30a86f909861204575845713b6321ca188af515f6197400c85e507ce1a02036c84f0fbe1e3403649df94420f8457549ddae162be24edcaeb13b22bbc2cd8af707c228824ecc3d71441275ead083ad2b2d209e7c98fa103463e42013c8d1004d0b3e41382ce93ab0f141e581490455274e9db93bf014203724e8c2312609273e556805116912736b1883c8939734a455083d91a41272617082dd1929271e69f89c59a5e0f6455249c397de14945f8488597222e2c1ea8b868bdf0ea41d386ac856717bc68f82b316711d2e5a48cf31a9e26a46ab4297ac9e2f0214ac885052a0a5c241443b88761d2a4e0d4f1178922e628b817a88231e1406e44079172104420348b1819622c245dc6b90c850ffe45d83fe937b115c32a4393ac620e4c3dc48c3a29a16c48a748b99172101a225c44b118637ca27fc50309fd26ee8449211082a481a4dcd2bb229240ac1f792ce936f42ccaeb8b948d6b13dc2d886b52a9520f63478699107926d66578d6904be33e24d9cceb1946097c6a0496d9aae33d412f8cac927f2f2c5cd8bb717a62bac32a8bd4922347fc189909086d313a41b4466d846619b213fc25f1775010e021827f291a2442026cba917962e6c5e6804d179d07ee32881fa899313249a9488b9012222a450c25b04c232fa257c4af1879222e44588a0923f247c4b68b4b053a2c8248fc93f17a907ee48f966103f526c60cb84e32bf523ae1129514852f2e9c14b8ae8914b1b3c36388ea852b0a5424145ef914a0aa41538b7089f313e42f744ff9362455c27f9158936313f427c84f722b5218e0d88fb4907346f441c8863237923e60b596d511f117be31b85ee935f2f1c5ef83d517ad26b60a480a912b924360d18fd8912f225c4869006925324a49ac85812e2e0b6246dcfbf0342458a445c8db111526ae2f2905a8c1734346878a951a1217c45994355800a0074305806283f707ec1aa44b781c212da4cec037010125deb77911a914f103c8fd489fa40a085c8e148358c7e20d243dc4052095201e2428a308f5f2dac5b0848516dd1a0636f86808eff47c48f48fe522d6145c2bd46eb82aa4fa4043464f87220e244ce4273829209cc06e464d90f625da30fc041114d084ea9382130c9e19342ff460b8f5e02a21bfc2e90c15003e1bf800e8a9b51d411440a588020292098c38f02610abe1578bb489bf1bd430f41cb8a9a072a0adc16309bd03a60ad80e88ccf)) (q (ReplayFast.packedGroup 6 0x15ae18f851705ff0bfca5f450188c652e217fc5ab0af5017e02f82ff009614043bd8e648a0306c40d78e4885ff18040c2811f1bc606b4701405f863e017c28b800105fe140426986590c0206140148f8d023e1cec39f8e071bc6377470193670cf617047628e7b2a891406000802300be14047328f8d0e861e94299c4fb0c31140602f800105ce0bac28085330a76065c7208567868e0492280c001072a008c02f84fb0acd017e00082e705d60b947858f85053a14047308029035a4b8c39f936710fe384c2b58f890cea19642fb804b00be233c758487f9f0a0004361839510fd196632c887f823e06123bdc1ab10fe3c3a118c2e705d208c4a1244f18a1613c43bd8326912b073448795ba9113573c18c84fb22290f1e4ae83c6820304049354105911204140819004911325cc9334101820a040481b486da746272a424c1bf146e121c56d45f9acce17e23dfd44b0f7e06da358c6b1117514a6b85875482f73734005817a89f318dc27c84cf0a5120f69938320903b0e9c9a846078876181a2e4c69f0b91164e2c989588d03121c34047e985ce1fa2225c45f0895019608f80649037032c4ed4027861e009a36bc54927bd199e17588f283eb1b5c333416382c607d20b0c1611e2d17e617285f8902f047c4a5481387be0f4c69a47ed922a501230fc65d155106663da81988be331945338b0b170e17c462f436586d6187c1b2477f8dca1b846ab4715a09e1c5482a840f22951c56206842520951c4664596f8820f041c4a38ff1020242422a8c54929c215422e4d4e10b92173c0e488888dbb56d49c246d98db225dc1a381a48db31b64b77819f03560d1c7ea46d9adf60d1c4d345d78dc21c420d2cfb521ea0694b7d45a98a8616a2223c449088e147c19a45a3909220e22c6c53906ea38bc5df931b07c24d922b2cd0b07c22a52295d09907430d1c852414dae1605321c2c1a323390cbe44c824084b71bbc39c84c2829b13642d183c506420f2403e832f0a3e053498e84e304b60e941c2852b0aca15fc80684d9074a0c8427388990a3e504427184d90aca15fc27283a10dfa07521d0c56509860e842c6883d0c091636102858d107202441a3953f11fe348a2c6cbc717be2f844c48bd88acb1be42dd8687098514ae26c85a3078a0c841c283c900fa0e94197851f029a139c27183b1190e50c42be88550df21b6c46b8899047a09e41204385a63a0e149d1839ba6b207521c2c5a3078a0f2403e83a5263a096c28f814d09b20e141cd86f90db616ec26186870d22182400380db0b56074c44582d92df6267c3bf82292a290e6e06d839a874b018c0038066870b036c1c2839b89c613642d183c5079205242738917028a0cbc28f814d263a07549c293830dfa0e8436d85d713590e1627284d90b460f141e4814909c6139c48b851f029a1be42dd84c30d0e1b64256891d0b56074c44582d909621dfa12dc5a309c606f44e64181a22a0d04887401188be0cca004c0092172004408bc117074a16ac3f690550736437a08bcef72172437c82a84fd061e045c861834703020e247d1418186de415401490df0b5638ec1c290dd03021cf4381852b0a260cdc067851883031d1c9a88228822f415485c802921be13f42d5833d0a2a5a242c68813103620741b793030f4a1d144648f8d0e8e08140e99061212e08a442982090486096c05a8a8f0f6601542b281c28023205c3f686dd102e1fb408b80110302431a08bd0550fda0dbcae7879f0e061e743d4830f21be13f41d583a3218e045c83090c3061a54fc102909703ba082412e90d7016a036438a88f51945205e3f690df102e0e241b883871f46431c74190e0902f34a42d890e10b02502439b86571f451fb61a390de8e6f50240354011a0aa3e8c010836f21be0d3483090970a36430c00490b9075e219cb06953f0b56068411490710d461524b88857d00220cda28dc4fd0a351b761b790e120c2437c2d8905510ce0e9600490b88303415486f800921720d1c1b7953f2c1a060487085b10737219c8304181a0aa0e8c7d181a1035641c485493ab04ee060208bd58120c1002686f905509fa0564357836f022e430c180851506820e6c7d194e7073a438486385392a960eec00488128737437c86190551dfe558c87041178d5e045c7d183a5097e3e8c1d280051c761b74b9482cb112a0dbc82a90df07364eac87090710b62246236ecfa3074a22541e086d3848e0cca1d2c36f20aa437c1d2839921c2431c2d8836c822f1abc86f8e3b022e0d2c86b80d92cea001c0314117a1be539c87085b10d5e0e7486390610a2e425c002905509fa38ec295881726ce3a040d181ad20e242a401d95f50e6e135c0a78715022e071c3f694cb0226253a2b2d3511f45146e016870d2b010de610480b4857305149788994855f1d1c27e873d0e0614acaa1851722fd077e4e7874a8263243c199411fa97e012c436811f29ce134a08fc86d023e0de417382e90262077c0a3c0db0a9a2a4a098d4e5023e1b4c0a382e5026208ea08fc11f01b600aa08fc44f28560004174921700960abc15c836f023e261420b82e905ca52e445589211dd5047e174921728560ae41b794e505ca52e403580c1023e253c44342b98096180400094e52c1a254c10282b905d20b94a5c86dd110d0ae6a72814705ca047c28d42af889e0d1214ecf4b1f09) (q (ReplayFast.packedGroup 6 0xf5455841e983b6122a0f3c41b083a00220f2c0010d921b3c36a82871291072e33682d4836351f40de81ca805f42948228187213200bc85381b106de16c40f28399074e42741b68f9683cb06c41b7802f214e411428181872132428c0f28f97073a427429c85b103ce002433c856310421c0c412882b0d5a032435a909b03d2428441e876b08f208a41208c8083d3106427c41e7830e50ac84c41e5805e429c2d881b106de41142818187213200840d792e30e7e4d9c33f942b001106c60c386af213104ae1c3812a830f0e848229059005e429c1c390a5025716c4433402f805e0dbca06909902563a0c0c3412b805e0dbca06909907123e5a017d56302564264822802f1f2e008485285ab0a560e0c82c412ba10a000484c9045005e3e5c01090a509fa032429583192c1a54fc3ce81a1043e4c0c833850b114a1524aba85c909e61a5c28990590f82017c84d825d10a500be00090451d06427409583ab0a3219ac03395db029200bc833854129ce5ca484c852b10da0ee41fc412b9d064274852904509fa04ac1d490990a5600a418c879d2636066483395091cea1dac1dc83bb21360cd41998513086e421441a90a08333322c01d86d70b9504ae033806b007204aa0c3c371213906160c28187225206bc9384187835606c48ad41859f7240f40d6900882f700040cc40c78436081c10e904080eb502c3c8883f0f2e1e34397878f0dc6054c16e84b5286a19744cb94012d5e11ac986801f060600cc9bd85bf011e22d440f931b0f9638bc1f9807303e210bc063880d0dfe1654493404fa8625c2c0bd943d0902127c0c28075009e343c6d28acd1b3e1b9c118404f82f6074403a818502f650f424f804f158e30a4684807128161e5c38f860f17d9013e03a818502f650f424093a308be1be4b859431000e17ac0f481870dc6013a0c3d70b02f61be49d1845f287a12040c28075000e50c42f581e9093e07945de81870c15013e0a8865d01c6502c4d49437118a1e5c3c8804f17961e3441f83d703ce50020f4c65d0426000c5658ac5152a1b7c30a8153281650dc3c7855728da20320f2cceb07ae340203ac18502f650f424f86f92862001c5168b3316ca2d045af83d702aa19745ac859b16ca2ccc24085eb00e906160e9817ba862001c0bd818503ca4e0c240849f04d607a41f083d71b46366c6c080e3263a0d343e68bee83d3001c0f2826b2706127c0c294311a8607a469f41e5800e0794135c975168107960c2943103ca368c1f08d428463038c4628bf283cb0794118940b1a1508c60c281e5281608c44898bbc846307940c2823107c22714643940b1a1107960c2817b06de079411883e1138a321c69e4231830a366c6438d8107ae34fa0f2c791107e1e5c3c6872f0f1e5c2c00180e30cba12349ff96af1dce0d3498e85d30dbe07944fa8d0b1b020b74155846b077a50a44068613065507961f089c4830b00040c28ac728622b34b858acb0dbe2b240038a2d02f62a944c7852528fa4c741a694010fe61fdc425879903ca1bf438788d7158a0784379949e83cb2b340f28a2c830b2b24643898f138905ee0bd8ac9030a0ee41ea89c484270b741718c1482f750c4003817b1a862d0469f89c5190e07a669e8913179505eeb859431000e0f841eb8975185636046d18da105c6321c36f8d9b01c612340bd82130fee1cc40f4421380025c2c6d0870f1b2e185437e8da31b36123432e80e30dbe000c9ff834d042621844088587078a235c0f08c7505624ea2109cda31b361234071872f03d33b9c5f7417b891a1974071815107ae15940bd82ab135250d446287970f22013c3c6883f27fe079e986858c830b50c40038a2d15762b3464381bf158e038c32e8185158a117c38780cf154a13140bd86c90f2e11243c683e8830b2b2452c858f05c650c4566970b15961b7c0038a2d000618544078865101a212c3c1878f030a2a920f2d40b1529061652c8ac9159a5c2c56587350de605ec0f08a892882291a0bdd40b0ac905b620a955e82cb1ac4341414b86ae11a488941478e621f6208fc0010d3a084a084c4a50e8220ac1108639084a19e426540318c720022000c0012ac65302015c741105617d2011c4fd034255ca000c1090002061408f8dfe800304240118e331dda00ac1188ecd000239841048e190e861e94a98839101b60d12011c10900563984000814b05ce0bac17280230aa23bb47588221006206841c495c902ca3de407d870a80470004011804b021200ac7308dc705160c7c3618f85053a06bcb038f8902f63b3410a808d192205b4ae493f90e761b843b385c51dda4e7412288570e9207a40f2858f0b86529a084c1470212051c723800103ce159c77841e78096051c723802b0002052c17585511d2e27dc0d0969c828f0c7c28b800105fe061408f86590c02051c1118e0682f70b9c174955a828f0c7c28b800109a61964300818500521d1c08f873b1c0e3774981824502f5017e27d8a748057017ca70802b00023bb4723888700523e343a187a50a6604260c2811f1bc100aea988001028e3c2c7588e61033e00a4971873b0ece079c2698f0b1cc2086c00094ed1eba00ac05c8e32805753b417480db0056485ca9289791f1237542de810883cf086c758831f1d9a56cc122826b09a2079a0a3c0010a0215ac17382e909a619640c2823b028d) (ReplayFast.packedGroup 6 0x65e206840f0011065620587430e4a1cec3e5822d07ee0f8c246933282eb088417f4163872a23a2093c12708d2004c0b1856a82df07640ea4163838e0652094d3df05061a9a093c1c92ccd000e001936a8247000cab6412180061de208bc0030d8903b600188648083010414140e5819a1462068c1f305b10006346800081830cd493d406780ce00e601b80390a2502eeb2c8327191d02de34e8327110502ce238834480ab01042e14049832e17e425a84e309d203344144017925a05ba003c0c10176005c22f800700aa03b400b800701b21464024407b8c7225aa024c017000e1abc02a80c10176117c23194090092182403d8775016649ec9c18127270a349c6948d231a4a34b45e38ccb02ea120414583eb0efe039412b407b800e005c06c86af00f6502423180490c12030405d845f016e03440e2822b0a265c0c3a8893b1af618e485988eb09d20c446da8daf07fa0fac85740d180aa502400386af0b02403205bc007002e1abc024805508c650242c086090ea235ec1ed85fe80f70e34115864c809304cc00b80d900aa02ec22f844701fa0124b8f8233103602da024c0552812001c05d8581002e00142ef84bb01b2111c0a2948702661abc060845f08c6048427184db09d20124806854f0082034400e4049800a07545c7807b038e26bc1b38049022d04862c0893b201a0014288823d122e058c4d793df022f045c09040ed894603b4a41963b27061b1ca01847b007a55840ea93b728fa0da202ac6f92b7e50f4060801708c6001c02a81d326aa074443485bb0aca165c06c86af0a6e05eca08900d022e2f1c090c95b106d045eb6682cf08b102ce30489570eea49ea02ac117000e56fc06085b70b7e5434a049533295e50f400b8005059a50340e881d309ea56fc00b845f0df21634a1e8463281202cc31683a92712030405d801708be118ca04800701b2111c0408537053a521c13c812124f65b343b8875f00aa1caa090cd7b129e234c4ab40b3a87a16ac06080bb000e03ec12180cd0a6e02ca08bc01708be1be42db8007281254cca57943d08c613e431680cd022e05142234117800e5024a9994af002e118c22f86f90b6e50f427c862d019a02ec12195bf018216fca86858d000a0b34a0685ab01f607442708499016702cc82e896b0f5623fc28b88d10242045c93d8221055d048631c94db0abd02ce24c855924f65b343f888d1044605ac3a187410e4a1e943be80b304ca18e432688df2169030600b845f0182001c27840c18176005c22f800701b20cdc19984e30572146409440bb81b6005a05bc48b03a901563aa8775216618f402a8a76802f0ffc0a480dd000a1e142e284bf02464e1425180bb2a22048406083812812001c15080172e2a5c2c304837d12ad005e1ff814901ba12fc09193850176030420883330702502400b80b70d79005e1ff814901ba12fc0918005002e104401f94810d8e1312150c4bf07fe052406e8123270a04840608005002e104401f80bb06660e04a0480070ab25c2c35e82a11a0e22045de43ff897e02ec202833309de128c23c83812812001c9d18581067e0ffc2ac4405a74612fc27780dd0196128c05d9359098a265436581610bea0f2a1ffc18d08890d0e855834321690c1e1ff8409080a0824183907a89df001406a8212882300140a4807d0821111e00282128703001c35742a58702131208cc61b0ca502ee2518005019e091c06080bb0232257422393c509ca188cb23407594b2306c03a83d7184901d660d82a51856074c60a859b14b22df430584ef185a01d430344ef89de2962305c2a9054e182a03acc15185629641b7945d190e2c0461489a9091a014403a460b985a502458044ef89de181e1ee8c22854b29641f08c1a85430a9415082a918f10a965f982a5171918061d486690ac917fe63a95871b4117ee9b38e808353209c0d481af207d0d7e3a388f8843343547ce81af2099085610c835f0012085405a435f842e0d7a2fbca670eee31822fac13103a917ae1f3815302a228fa2e9c14d066e1e2a278c333066e138c0a684750782144a000c00109e11726000860684b7000412d45c580021d3a2e1c00113bd14de00085368b8300043da443d800210f2166c001059916fe00089d4872700041c940438002010a0fdc00103f510ee000843a8b7b000443a422b800208aa2c6c0011265146600085188b0f000446b457b80021f9a2b5c0010ca1159e00088a48a9f00042a7456580022392299c001111d01a600080688a570004349451380025ca2280c0010e3113e6000868680b7000402d44f380021f0200ac00100290c9e000832689c300042fd44d3800217fa265c0010e7112d600087b88233000408c447980025b0a234c0012b6111260009674885f000483e441b8002242a1fcc00126210fce000933887d30004a4440978002025a1d4c0010db5053e000814e87431be41c8c49f09850db65528bcb00a22d021a2c00113b10cf6832821523150c7e104822120fe41d419e907686070824110907e85ff088c00442eb93862f2a173c2e717a10ba65d4805116410b9e0288b4685cb29540288afc85632a9469f8ccf1a7a044460d426b903209aa14ec0012cea03f2135c3e71146270211fc1d7047d08c60a881531521087e2fe860309e5087600087b5108d084e00084e0840f000442341f187c2))))) (q (q (q (ReplayFast.packedGroup 6 0x136c26c956308fa13d431780df0056499c8f7800b224500ae33c842518f1002e05e802f004a50acab1832109ea02b431780df048208a43a3810900561cec92d917304f2002c8e640dfa4e247d49379129094a1cf43818c9d22ed02b605e942b048208a401786af06de0c8426d95630eaa1a2c056839d074e00e4031860d278e03cc938912901be068c8d594852b4d03cea1595630d5e02f40178229048202b41ce83a70bde1d541b7863d1af603cc07a83e10ec503d607a88eb221647ac0f991ee81eb449492a81f324cd037e938926f225249642d8802512bd02b6a159563017a0904114875501be02b435740f3a4da23ac8f940df830a17cc31c8906815b0904114802f06de2e1c5c694310c7a2e548049271225202b409483e724b20e6409740ad815a124c1b79271020249bc89483990a461494a89925909a21d6a05ec6af2ac650ac003819901b61a2c26a80bd018608ec0eb938501aa02ac06488990b8a17041d986b3090217ac1f38a4f035a037c07980f5021a2ecc5fd941d0e5106b62e086b317a64fcc1eb8be6817b02f404d87c88333001c06a8816831f50ac804883d1ffe063c015c02b0815063e06d802e80171d9c98182452b4a002c45c4177805e2a04110820b21f905be483816f1212455a0b7c1ad10c5058e0d7816281fb519c12c86a681cb1a8c064869d041e05dc23380fd0d464ee4255918101ca164c2a181d503d20732072c4ab01fa1a8c9dc869b0d3a46042bf81d509a60eb448793cf028a079407288150452221436c85f681fb12ac06686a3277205a4064869d09ba14342b981d528224f3c36a87130a3205bc0c7822901fa1d540cc801d03ee120c29686bb0cad0666009811b0401063eabb811b02b505bea0886d5279e0334064832f03de17040b741778b6e0dfa0b4c4ab281220540bb81690d464e140c7806b1fca1adc5e38041054e339a0c7c6a3270a1a7414681690a8e4cf423a8f17128505dea04865702d3205434d86912d9a04ac0a1c4f31eed04ae01a887106964802090c3352d9900d6915970523fa04ac915916f0a2e05dcb8291fd02424d2401a8169222624ac01495cf10ce54fc02f87a707b208143178745031e3fbc0a1933f2b3a465c45b91812aea09dc3518710831f5c148fe81212692573c3ce931b1d06066490a8e75232d05de2d5970523fa048491593490656444a01ac0352e0a47f201ad22b006a04ae9169113025645ba01ac121006a444a090c30f06de22fc1c488031fdd00d691583271fde3a0c90a8329232e0da42d585b3006a06ec1cd4035a69200a4444879d263639d41de922b0a82542401a879f0e064c0c98a8845031e067c331916f061a145ca9f812102ed0da69a4922b0657219c8b74329864e06647f74327a69200a444487a70e8a1c5c91584fb061e05a402587e5232e15248b788672ae654fc2d581432aea4604acb86a3116e09dc388431387a20f64b5e431192220c4c45342ff8dce1b8c6db41a98352209c82981a120dd0bde1ee83db15bd0b0e67483d3151d0ace0cb92d3084a433a083c025035a089c7424095812a041a156c22306f10a8615988bc837f06fc4248493100d07ce29c81f2853b584c1eb8be4851f579499181d88253140c0d7887a801f04a47ca829d210e539c84a828f2126425427b85b102523e5414e90870542143c00482ad073a0e9c84590910a7219e42b188210e06410c849909509ee16c414e9087001e415a156c29d0d5e421a150c29d0642421a007c00f2af504a6821829d210e04a484a838f212613dc2d8954f08b6415c39e84cd001e3a3214ed09302524254821812b20ad003e8498517212a16c41a0834b2112423c41e942b211a0024007829d00ce3e52007c15906de003c7ca813d035e10b419583cd2121003e1d3839d2122003c845412b868e04aa107c00509b2138c4ac4129a12604a48329563210e410c15083472b9e58343ce81a126363e54741908b1cea0ee41dd86d3211104a6ab190872086152415082ad210a424c1a3953f2c1a0814114820f035641cc7ca8c8b264603ac09442ada0ae410cab1908705421b5c37882c32b9e1e7c38187a30ffa5834a9f802921260e0c18685ab055a144c84742c3868e424a156c62f040a18dc00488d92b3a16bc84890850cea105c156849c85430dc41c4908b1d063e5214ed093212a13dc2d8838f208604f40d78f8d08b6530c29d908b20ca1e1c5ef428f86de1abc1c39086820f041c02041e381c205fc0f1404185fe0a7459786e7051e0a845a786151456055417b87930fba212c59e84550c92010458b82af868210d2020c29d165e0a84391828f05fe2d3c30a8a2b02aa2cf422a8c370bb62d3435781350bca23bc5868b5701b601041618240851f0a3c14e8b2e851f0bfc12f8261162e2c3402081ed279d01065158b3d055e2d4c0aa82ff0dce0bb4591828f05ea1e3c3c086f9019a0a84460941104a6076c36786d503ae4cb45a8857b08fe03c4020801c80031eb42b7857309ca000435542ffae162d5214ec1d305390ae60eb871c82cb1b8415c884b02ca190c42f86bf2d6d0ae6370883110ba0ca2157c3e114550a8622f93a3053b2d4c51583e1167909e620080d30f65099631b8025045a102c7388741099e20aca7a422ba85613520f9c503081619e44a641c98e8213449ad4195804a06520e2d4110911) (ReplayFast.packedGroup 6 0x12d4165803f0a25040e19f96cd0fe2040c03d8141000e068410183e72862088c1eb8b8b17762fa415586bb05aa0364231825303ad088e05181410fe20684101943106de001c1f396cd020601ec51f8a4514722944a05878f0eba512ca6b89a90742292a101c1a12c4629141e78a42834321cc11140a38146062e03d81d48147080c19f818b038e050400281850342036c06c832f0a261704051801c84071fc4b6689910207040c19f418b837605043f881850406088c1a08339005a404c0c591b0844721e41a388fa8407236c1a388ae83af2e7c13f8be680f75b340e98141067e1fc40e786fd270a4e0c145848100f606140d085570dba1604b889407093e16a405b927b0446264415d81d703ba0f5c6c78c2716ba336c028894483bb2b7c55f8a5f14661d8454541d787c20f5452b8ac30bae2a1a0d0c2cf0ff615b40804185ac2603d203dd38505161bf40a0833f036201ec16780f507b60f8452194072862321c1d883e714a2292c523834d0cba50043f78857049e118c527407ba7061fc41768141000a0cfc36e83690b02321c1cf87a101b613d4285801f24f605d4387804f04060ff403d41038442036c0814141867e044e01c83a48207141c8558341216903b6249814081d311dc1204089811201e2047c65f28224f3c30881d72d4a03b2044c45d035e243203cd15b030a023c96e800501b600e4004801d011248ec0ba955500f1023e14b92dd030a40f4010808f25720c041a0851524764624016851b0e1a4b0cab5800501b601540048175003a0ca4acf808907b20c4c39d8a67237e154c08980e8811f061406d81a1030a0a5c19084d9066a0ee4afd84db0d5e0dbc004808f25b60e64961931d2476567c39d931b1cea05ec8df408f830a068441e92d30012023c81e82b3020607749ae4201829e0fa442141dd82ea48ea0d0d2dd03424a940c28751068e54fc91d80db02e9068696e92a50992061406d80d9000a00e4004923b003a05d4044890301f601a41b7876c830b4b6496e834b22b60a7481e802103ba4b7491d838323121994b598185034208140ba82ad237e026c13b8201275613744209318853b077414e82b9070613541bb8d2a85734b741a592d8853b4b748c4851722b64b641b7806500120d2c01292dd24760e0c73641dda2b64b64952829d057207741b78065001214fc91d42b9a5b20d2496e41dda2b64a9401484c925b20c643cf870324764b740ee9188853b4b743a892d9254a0d248ad802909920c643cf8703231253dc91d42978a065b92140c26b0502222a04ac12f0129028e0518238847f026c117c0070185085626a875481eb03d45fa8a4d17de001cb8583e717fa08bc5ff821517a20a746438bf901ce0a2c9c28296842b0854526422f949a50c410acbdf07ba2f4207acbef0e1e03d4b858bfc81eb2f04526800707ce054414c8bff052e124ca0585e50f261e5c3c7879101e61dcc3978781107e2fe410a80f517220b640578261057208ba07acbc10532001c1f38bff28161e5c397878f0f021e4441f821501ea097c11f40f5978203d414c800707ce2ffca058791107e29340a88493052e179434286b9186e115c5e8429988be126a11fd621174508561f38bff09262f04371829702a62ec416a865f137e0a64a4c8685015608fc5c840b5842a02d41118378871f2f545e68bd31796039c5e7405d92d201720a3d40b2c1e5002085c1470215017e28b931700bd0e0ea48846100690e061a38387070506ae15688b6832b10340ca40a187ba204a013c0a10355007e013801e85ff1ba417f4043828a010a0a4c14908750dfe1c9814e83eb1b3c0fa437d855a227a041c15101050bde17b896e84a707b412943278b7216dc2178403064e15ea1bcc20d044a41021b4c0772862232a197c54927be082e3ff8512816b002405a820b04290cae2ce81d8865339fc25240b78d3a232c2b380b6864f11bc21c80148637151c02a836b094250f2187c7b1222d06ae22187cf134505c60b882ad03563ee20a3c14708550c36b578997082a11aa164c5e501e50a9eb07940a851b21f4289428591fa3ef2136c01300760762122c1f70635083e2fd873e83ef00d420e800e83e7003c11391f2830f088410d818683e30894111905283df018426b81fd10d500aead1802a83d312b49d641238cbe185409141e583ca326c628825d1a35079645084ae83c70bd49f682fe839b33f41f08a90835b054c0aa8a24835708347d341a5883e00d20cfc005078d01164ae801d008a0f220a6c3c1029a0cda09ec00f027a00947d4418fad0e009444e412991160b64005401f91a23eb400f9046822b1d743c081e2821b4da400284d6821305540794045808a053a080c9cb03e235741eb8ab481eb1b9c3728bc081e71b8c383899281bf26dcaf340bdadf606940cf81ab1fa902b6164882080570324991803b022a056c00e8285038e025a005c0bd005e0c8426c9563285608a4056862f09aa037c005924f224e49b428a8025068239c2005c32109b202b4a1584d501be1abc0058399285614bc05e8241045200ac892911d0b8e0f141a08c5881bf20f41368336805750ac26a94fb017a08a406f802b200a0fbc92a40df9fca0fbc8f5402ba9f61abc31780bd005e0dbc19084f5094a1cf438185b12a960fec0c78ffa801702f4017942b0452090405684410642)) (q (ReplayFast.packedGroup 6 0x1e4c425800702ae03cc1a986b90aae5044364862b0986131424f844f0c8216c45a28869014503460038aaf1452299c155940b092617940a9879101e620fc5548293093e2a1426186c910ed020e0418aa1000e28a4557940b0f2220fc1558aa52c2e2902041c00701a2020c077c4810405034602083df07a62d1c03e8b3e8107001c2cf81550dce001c17a87970e5e1c7c0418657010d02960298083010d02060aa80071aae042c5a486e305ea1e5c3c8872f0f1a20fc0408d2b009e124c045830d1a9d022e1d08c8728fd02061ef83d31aa634dc03ec00123a5019e03394090dde130ca188aad1452128455086e71552022c5204067a8121bbc0308d15098650c424084a100ce0f7c693804101c623145e340679a2a2d1c6948d4d011603d2030c00300022592001c4c700060184377943112b60f7c1e98ca912ce00049aa406192da000c0038963098e018403e807128161e5c38f806680fb1fe460f40678c1e22aa030c0070006074465484c702aa0f7c1ec895b009e018412f85e5162a32841558493190e03cc6534061a8fe2d2498e8c87069a051c6a740038006304c03381d119e1000e003806719e2000c00091d305860182001cb2d098e035c0338cf1000233cc64a8617139225b436f91d319d216540018cef07420b0c4ad4067800e019c5db40038cba038c0014067965a131c1ef895b00ce25b41ec891319d2321c6774067898e0f7c030d43112b5000e038811700061d941248858802b142c000869f2b425c440e540018b721314000807d002a0e8c3c5803900c607440304015800e1be4261807d0002558c00b806709020e7c24f85b7002a15dc0e9859f0aae029406b808100021e2c37c8575000a034469c85210729035e0a881551659034632d857703a6155c2cf80a5010250dc058970b19e502965148a8f155e2aa40a99434810b187c55740818b3e02141408051052d019e03e85710aea001436486d50c4a189c30e81d300fa15dc0009563002e167c22784c3073e127c02785bd0b1a24fc0ef8081020609a416a854d00ce04ec36040819aa233bc5a28655194d01f60e986f9281a000400280170986001cb858657059a01ac03e878b0b6e020425094af0b3e029416a83951fca14b469b40818df2130c00384b30d461a440b4856f0ae65034000801700fa1e2c2ac806b000a0b3432b845f2e16074c2db858d0fa61cac4ad88ab01ae07443f1817b1fa101f637c84c300fa0344344407d8df2130c2a384750002001c0358005059a503400b865708be5c2c2508473295e54cc00a862d05060a4403e8080814b1be49f880f70fa20dcc21c8345064e1b5c05240d18002166c29a878a810300142d580db03a6007400f859f01a208a41424061800a018404080d9042502560388073183100060008011074900061d2859b000200142dc80950a8a070c6eb83370ba605342c184e500aa4bdc339801d01de144a0e1c45f0749025621e83a880cf44a44cc910a800300042cd86ed000a07d426584c280030e942bb86af0dda0014033800101b614ac0fa85012b76245419981d30d221a343008437012a070c0fc43a58b7213121cac26b05aa1582108d431281905de5968b31144d031e0bb80c7001e089c10890fa8457118c115439391fe05d43d5438f8d9210e42bd40b38166100a0fec1fd0e010e1601c806286f3181434c868f0a650dde2f9863f02dd0da64d884b48673139c2728027040102ee2b3850b01750cbe2c89116865306bc382831b844208248404309800a01fc10e890e846b5c2c30441e7846a079c184420da20608348a843118622003a18cccf107b22a3a189c15502a628ca180d3830d424e1216fc02107d9017644b933d00b906f6ad593f108be06f433842c9809e09fa117c45f045e0274254939a858b231407a42b99592013c13f83dd1a7d0a167d5828520090ace00389d0854f0b2c143429d87b234ca050c0a102010a5e5db8bd5286a2f3a140cb2d169650d45a2427f9a4609fc6b383e1156509fe9d1943d08be1abc27880168153032c054417b896a22440bd4253870a48ea128c5c10039088e003806a8407504436484c283f31dbc02789b507ba26ca085ccf305562d22081d70b02161ef4081410bae16042c5578cf51aae2d2c373814181c6121c4628bd482170684b8584850216341c27582ab02822a9c6a485e5021105061539398821719740858b2d16922d0c30a801903f2055a085c10b273205043fb8cf3155a1e6437182ab04a1068622f84a92be105069cc87f30fba0b7c3f788570fae0fac2f280e708d610ac145871b00ae325405581ed0471042e6768d4902a60aac1644103a6b21c3c227810b0cba040c5538cd11a922d0c0a881e10dbe038c3f58c5c820719740a080e316921b7c2f286150032040a0a0c3eb0cba4ddc3f7885702822d2436f85e50207040c6c4414187d64ddc3f987f70e621f5c298814103c2335448f80e68283299c7738b868217113c5578d4b19ae2d2c1f581e102a2038c6bd8c65015e042c0288bd4820711949c281d30516055c6a98b490ab60e3a051cd471a9a039c6a9407ba9ae0f8449e4017867e028ca3e818b0b360f2c06d81450f1606c403d800511e2040c8e9943d000e151c2df831b058a0344a5786bb2a0a0a0400b410381461e2c8e9839f2879028e05181d1067e040c01fc00501b2) (q (ReplayFast.packedGroup 6 0xf741ed8a72800b00141464015800a00520e1c005043906f60028250834f0014100419d800a087a0c3c00503dd0116002804482c700141b2415d800a0b2a0acc0051131055e002895c828f00144a04141800a1e8209cc00510b504d60028206825f0014182411f800a1eea078c00501e10476354951a820b094c88c40ffa43216c490d40b3834a10843d583e9016503ee382831b065d03b6858834306760d2485f40d7809e0ae413f83db12f503462ad80c481930dec1a4960c818b00fc02140bda47602e610b91c8816f0cd400b40ab8bca18542298e1480f734b46958aa11a4a348c22989aa80d7226c17781551559014e00380d6809705640ae81b480875c2c02180a3000e2d1c0218cf100a634a40a98d530dce0ae403580ab009612ac24f8d55130635342f28432809701ac0258c610086001c5a38d53057201ec6aa89830bca124c91a823723dd01ee0038b47008633c402994311a5101ae0038b47008633c40298d291aa60ae41238d470c2a114cb3194311aa9012e0038b47008633c45558d53057208140578261026a003c1178d468087001c5a382b9270a0a2c5e88aab02a2010c63081cf183a01c4025801b2862334c69481150e521f1a025cd53008631840e782b90bd2001c5a380af15560b9c0a88bd1270a0a2c1768d5505ae034409c96271a9a34a424f81bc8087001c5a38aab05ce05449c2828b05da354c15c93b303c235540688cd30bca03b2019d4650c124ef40ce40298b620e02013d42b07610076014926d00164914892801d200a04948f88027003a012c097802902de49b40059245200a44940c383ef00d500a60059245003a40141c4912523e2010c01780ff030e49bc014801d200a009c021812f0002002c922838901fe49bc34e850b05a6495401980fb224a142432795750179009e03d80270087012c021402780f647c4000800b248a00748028389004e0104892802f01fe061c082926f056e047c2a4831d017a5b9a03dc00b248a00748028389004e0104892926d02de01ec0178105016e0fbcb73806b80d6495205bc00b248a0074802838900f6009c020802f015e09fa03dc01d02ad01ae0059245003a40141c49125063a005c025802f01fe47c4110926f2ab2104c92e843708d9009e0059245003a40141c4912500d600bc07f926f004e47c40c3953f005300040059245003a40141c49125063a005c062841308464974933950b0a3a02da013c00b248a0074802838900d600bc892802924da05bc1db83b107ce02e418e801702c6104c057925d00f610dc0f58027118e469a05cc01d24da002c9229005024a4492035c00b248a007480291250096010c092926c8097002c0a34043803a010c0059245200a0e24b069124803b0074936800700d624740259266803b00740059245224a0e1c0d395db264600ac01780ff028249bc2098423083a497493392610b9a129c08e85c9029217640e3837e803b002c92291250192070c18e80170072036c00e802f23e2061c00880b924ba10dc0a683e88387449400592451d761d0c3d2802926e6583493683711d06495207fd1f1005e002c922842701fe4492025c04b090200049c181c328625c420e1c0012ac6401492281c3074649548f881d5263a07140e583bb0632493403384df0661072e674970b00cd071619a96f68387088c802417b84761a2c10a4043808602f20abd005224a49b40059245028e0492021d1250056558c922900507121b5c021953f028f036c18e4043a3e2081410491cf00860fca0a0c0ff23e104f60029323054d04ee00280d5043904de31a80c68253036422341278c720222085d42b059d03de13b812681bf0d2c492406181220d1c41c403fae1600fc37c800123a6248c2dd859700c2517406f8677133a144c9d140df800212e41d88055274501860308001007e474c37c85bb0b32048449180f703a6339c5508c171a562f1c11186e700e2175441b878f02fa1d749f54061807e074c37c80010b7619f400b970b00c100fe35781d30df20004b8593a309860c8422f83a70732136419b85d310d2248c2dd94110216037c01f85a303ae0f5c0e2410ba746036c35786f909860e9c09e804f08be0c8426e83a107fa136419b942b13760004434941112460e642e984f5089e5c2ca18945d03a600fc0948837040a24fc0c0834106be48dc90c94c31fe503de1b786af27460dbc111836f0df2000480680551201037e36594bb00c1034e10280de810f00042c040539aa62aac029815305da019c58e80d30f2e307438f8071010d034e176806f1556345406981370572124416240d39556014c37540d18efe034436f8cf303a6354a068ccf503a63552052c65f049d028e037806103a901be0dd800300de02040ed80cd28221b5405185c103b1028e0ed801c8103000c0698081279e018405180a506c209840688d3681df0f6467440d184c22ab41ec8d52814b01fc48780430505028e030947d0bed020e0338bb681030cdc28f941080cf019c00180070b3e02041308aad1aae2d240aa940b0f2e1cbc38f80831a5603bc0524083800e2d24027808b288a353a040c0670106020455640838006019c003859f0106013c06886e7000e028c5a580f70282354207bc3a1190e25c2051c04f000e028c2408493090a50f45a28c871319028e02785e50dce055417a8791107e) (ReplayFast.packedGroup 6 0x50ac106822b034e055c0538317047a42cc2b493df106d05662d880ff07de3fca0abc32109ba136441e819f0426591c9db413faac60c3c0c080c48173036c007942b041a02e4a7d86af027e444420a804e827f08b409f921307de3fb209fc22d02e502e6a1580db013a50ac0ca85b1014300fc15c409d8c52003a02ad563013a486c91b911709fa0284a15807900aa1abc1cc80db0172030e116800e8173036c435800f0c8e0c5a050d563013a486c88b95630142003ca15822b0b8a05640ad8079070602e43aa40a1aac648dc01a834b04ca50ac03c409daac648dc0508035069645c428b9117007e50ac03c84d507060994a3f800f093600cc9ac9717190e02743a540a1aac650ac03c80db2ac6445c007822d004a102c39d87430f521c94050920f107a05b491240a1aac648dc1a0958122e1027601089cf11cd026627b820f25c501ee21281c880ef16c422d406581ea2f1c1f08a428067036c01f809907e600cc4588157014100ce06d84bf01b602641f9803f00ca1abc11780a1029a00cc152807709aa126c00b8954806702641f98007045e036c01f80d503ea02840a6807f01860274357807700ca09fc03d8033076a101c1568a6918d20f8462b40338966004cb85868f0d4200cc14486b3027d026606d84c501aa02643658045043b00fc050407b898a1b24af886fd00f5025e36584c480f7025c1a886af2e160cfc03e80a300f5025e2628351066e025c27284d90dea09fc42a931913a60c2a04bc33709ca0ccc26286c7277e149c04b899506c621aa0e6c481097d01f654881cd00fa33dc1eb8ce6839b07346734155843a0554625421d843a01f4626421d94ca0f5c6254217807e0752052c29f0149019e1768066837b03640de42158002323a109c6d5071d08362ab84fe840f0004aba420380025c420ffc7530169045614d811483d70ba454241d78002275a0e4c503104607249fc41778b4e16942aa4047a63a011c09a4153800255d42868710829f0aec17c8586820335041b681ee80b703d459480511515010e06080770002155c0219383010e5c4446584ad093e0e7c7a9805b029e054c06d9563016a17641c9810082a717c43aa414f808600040a986d101825c4403b808727060e7c98e9385095a0b5cab180172bf60f0c2a8814f0fd2580c4354153818200040219711010e4e0c1cf870f2e41016e29782fc8087016c003807708c605dc021815303ae0004b3c831305fe030403b844f0aae117c08081ff07e207ac56e8c8707ba35da0ffcdad1b6e185413095871c2907ae00083130aae17b41f88b6d1b6202bc21941d782a603040008d1b15362cdc68e83dd02a21b7c0e68c871a32197407187eb0201054e06080770002155c1ed83e1115a054c0e68a9d144e2a7c64386e515321234071825708be04041f58a9682a70f8445683db018201dc227855708be04040eb8153190e010455b823107e1054e0eb81bf02a5075e5708a3715aa14941f241538bda0d4c42e886110961cbc0a98a2f0e6a28d20a9c15303060fc456c41778086030403b8001038a0554294970b08be04040bb83e114ee29bc4568a2514d2039c6438a7082ef030403b844f0002155c6348c8518f62c3c64390b30c2a124c1558c7d00320d4a0aaca6507c23142021c0430203000406b4043818200042ab804314ce31944bf8c4b02aa321c62f84852e2a50d2021c1eb020235ec00080430efe03042ab8cf5151e014c1ef8ce7190e33bc6c488610e5e001c1519445165904066bd8067000e0a8c16c91f4818301dc000956302021d34b85947f000e035c30480c103ae05dc4b895df06c105de2f481ff04c205dc05780db0011075e060810103ad0306000970b28fe1d3403b80d70bd20404304845f000e0284ab1938527065c4416b849f06620304134804302060a7455441ffa40a0d1c91c41f983f22b7c1eb8d9283f30f841ea8ac282030004a1880a18202262c050804283d7118c03b417b8dca16d204dc0350356083203bc07700020e6a03bc09b00ee05ec970800726b20b6437d832c82f705ec9ac95630136135403b80010256005c12a81e507c2298a0bdc1f90a92026c9ac807700024f7c494817b12fe1d34b8a857903d507e6000890f0e9907ae19181ea8137016c34e832c80ef07e404d81ff0002027c1918076813f0004465409b8136027c06e420188a205d482641f983f2080404341f5800e07d2100c6ef01ca13020fcd717019a07d698280dc83df1c844b087da8177000405d41eb800215f4b2c880083bf0ac45e541d3939e2f4a0e8c00b223500c6018800e832b48c491c800f2446065488a41c183a2074c42887e1150607045708aaf153e07ac0ef8ade83d71b9c37c84c5089e117caf182af15a9077e15a84571599075e00382d883a72a0c0e08ae105161e640e88a9f05e6054c0038a3683a32a0c0e08ae1000e074c56f81cf14c2163c5289359089e117c5668aaf15aa14941ea897d158607442ae82bb1572321c0df895083a32b84557852514ee1824b49923883832b8430b82e104ba097c53b8a9f03822b840e98adf0dca0aec5468851039e29842c781170cc62b6c4d28ae1155e1b94292864107b616842f041c184ba29dc15d8a8d058e28dc07081d315be294414581c1039e29820e0c7890eca05fcb5c81c0839712ac39b40a1814204041e88aa2838b)))) (q (q (ReplayFast.packedGroup 6 0x90400c40418c62123a00cc06902aa4e0c2409359089e5c2c3aa8013003204fc36f80a12166033c05c84ad093e06c404c870f0cba03140b9868100da0fac3f983470081033e00c81c5018901a600c970b0eaa0314009813f000e06c41558069019e05cc07380e5041d039e06281c50171039600381b1002604fc643809901ce0282067c45f265e1fb4137812f02ba0a0a034c013027e001c0d88755034e26f405040198a521b9400c801314ee01a453780cf14ce083c2928c8714e229b4036c4550c2a18bc859848507d601b4a4f40cf8032033a034c01900d2033e53481c514cd01a622f8019002629dc3178a6d21665c5c9ac8a25115a055424981ad097e127c0798a7080831f5c214401987c20f7c372862f0026033c4468c57008a3174643861518be01a40aa93590f8a113c5858c5b1af64e6400c87f31b12212c02040cf8c5e22341f083df18ae321c62f80690e1e0552034c3e10026011417680070e362c2c2468d7b021101062d8864080630c1caa081e6805b1004a15823c802750c406786ef28125c2c14c84c3093600cc35784f101b2005c0348013008234ac4ab86571f3e0c0401840138dde1abc24d84c3053213c400b84a100665c2c07280cf201a0e34aee970300263c5c0ba802d170d039636e8211019e1bbc14c84c30d2203942998016819f517ca1880330282033c34a8240819f50c437793b30532087429980ce82831bbc14c943128be17f430180130d1e051c0a0821c828f13cc0a3841a82c70044330800f00724f82088c0ff00a2056a068c837044206a2067d47d042d0006011800080cf0344022d70b01ee028c0224055ae16019a022c0f719ea001c5a58aaf018a0b443c987970fba1cbc03281d52e1634b46ab804f190e3544243818318ca01146a5845307d61854218832500a9011622f80cf2d5a22c402240f7955e03145ea81cf270a308414580f703c2335c0888d5100ca07546438d2c81ef2abc9c2800716962f5402886fd00863194b858d431af61824057800903fa022407b8170826f06ec10b40e5808605a4b8580e500050176897914d11860d1c0624041808209fc0578c5680271a8434e970b094212aca048f170602072c0b1946508ea0dac9d78013262623843598137052a01745c441638956128434786990c0617f40ec819d09e6058a0ecc301095612842a58f17042e0764399836683b3004c0ec403f807e2f2202dc03f00b5071601f81c483bf00fc0ef4213807e0d8206bc03f01ad083e01f874c831700fc0c541dd807e07720c2c03f030903d601f80f483c700fc0f141e5807e0792106c03f05d507ee01f89c683f300fc0fd41f7807e26ba0fac03f0f5d07c601f898c83ab00fc17b418d807e06320e4c03f171d070e01f947e836300fc58741a7807e30f20d2c03f1515068601f8b28832f00fc6714195807e309a0c0c03f146505ce01f8c7a82db00fc618415b807e2b720acc03f15bd055e01f8a5e829300fc608413f807e3212095c03f1605041e01f8b5c820700fc6d84101807e2dba07fc03f16d9030601f8d76817300fc63440b3807e3392056c03f1865029e01f8db6813b00fc56b4099807e31f203bc03f16d501ae01f8c2e80cb00fc4b8803f03f1016613d82d480af05d40f8915a80ab040c134963d00ae1fdc3cc806a807307dc008402d906e022447581a880030004b8580a31336271ca3f85e512e1008eab180210002005c0ea845f02610086ab180870042008c1cf84be80474d64043809f040600041d79717093e008c49b8554804713540518101034a4f141da4021810e0eac25f4011804e008c8b69201002203142d89203000e00e40168055070a3f9c02c802080ab126c25f808707560dbc0104039807e033c123845f0e1e06640ea886f038e070a016c337130e147c12d8202802300fc0084023807e009c011920080235c2c00b812b01b6004422f8337029a035c26c84e5067202cc1bc831080475c2c07a85b12406008c29283e1149d008e07a970b17a629041ef80652862013c10a969517a900868fb802d0002443428292011fce008401c919510de4d8401180f507b2201201cd1f70362030410287470e761ea4981958129a618848fc402780aa00e403b86af0132009a03dc2b30015009e04e807b260e027403d9563004d01ee01a835703de099c0d7807a813b53ec25f407780aa01dc01a9563014e03fc04e9218814f1abc04cc399097d01de01a956300ee0c3c04e911480ef00d4ab180770132029c492409980ee50ac0d1803509aa0264053c5b1013b0d2c0624099a472466404c95da80ef00d403b807b1fe650ac91c84d50d5e02661d392310cf21064a188da480f7140c16f40778b620d2c0568e80807300e403b8099222a1abc1b7839d07323fcc918807b01b6003a03dc679045a01ea04cc0770b620314357834106de0e741cc809903023fa490581af072d0266a1580db107a02740274077a85648e42d880c50d5e0d041cc9211246a036c41e9227032e013a01cd42b014e48e42d8803924220d040624039a856446406d800f243a01dc7fb94fb246a041c0058039004a48e4ab1883d01b202640088105263a0d5413b836880ef0dd429c80772471029e05c832109ba20f405384c303421b1c3ea40a7aac653ec41e813f01b6003c116815908161cfc9b386af06de0c8426e814909b6) (ReplayFast.packedGroup 6 0x19a020c0570c5e01bc22780b70082029c109404180ae18bc037844f016e084c009804500ae0314154889b0f261e44425883f008219140fd40a7818a015c0098067008a0aa405340b7813e243a020c6b90081029e37282f10f26212c24a866e813f036c04f81c700c615ac0de409f838e04a40e7809f0326004c16a409f838e082a02bd70b00ad027600091df035e3f7a04ac0011209022e497837d126101de7ef844d1f81016e11d92e10031015e02d8057042e070c0e4807f04f6243a02bc05b042e015c003806b8332018c03685cf2bca0a3c36a86d128221da202bc05b00ae00040b7800700260a841a3806a80e7144c06d80f12e02018a035c00b000207447fc81af248d016e0e78057270a0a2c003805b02b605b408880ff00e205441ee81c32706030464384810206038c087872d0b0a183a032c1e10031016e02b800700b60f6c1f093830e1e2adc51a8ad3093e013c1388ad880b7004c05383e115c1015e0628013008a015cb8586fd00b6057c66a81cf183e017e3de85d680b75c2c5568013008a03145a483df12260f646958d4f190e34da02bc01300ce085c0dd805700be01fc032836f263a016c0e4835d0b3e172c0f440658026088c00380670002167c32b900680bf087402b82170376004c0228067018a0dbc02d82a901de2a3a02dc001224e00748ba800b09fa017c923405785165c2c10b801300ce03145568cf300a6078c1ec87911a6e1d64487817d036e001c0e94023855a02f2010c221005d005602b9117018648ea000c05b039e00040098015000e0b5200ac0010026008c405808b0c5e016c021806f010e558c102836f12690006011805b0026022c3178043040a021c1b781e100de0044a9f80150002167c88540158026010c0f082050046021c1b7808b0c5e016c03780112a7e01141608015004244641c285e506da3ea2011c05b0046243c0099563040602da011c0230026016c02182070322142c3ef80db0041008e02d81cf0026022c317821500260084011805b038e15240cd851280b7004c0218087013e085c37e938526b20aecab1805b190e19cc03b82170026010c37e970d010e016c9c1891d26b202ec64380652ac64e1414582bb011608141b7804503be179480b8ff72a7e13b202dc2170026010c37e970d270a0aec035804500b628a45518a550ec22a1202dc05b00d6019410b93850516004c02186fd2e1a0aec2ab809507b207c460c80bf199901ae02d83e100e601ac52b407380b6022c29280650dca085c9c2828b0026010c15d85570b1e16d44178759036e05fc1ea8a8680cb022c02d86e5042e4e1400980430576155c032805100e6163c04e80c70a4a16d4416875d019e2a34b608ac2819f022c02d86e500e6163c2ab821700ca027406385250b6a20bc41f882d0f0201449c2828b0026010c15d944104962a22063c0510026010c37e970d270a0aec02281eb0ec22a8a04ec07300ca014402d82170026010c37e970d270a0aec0438c87037e027402285d703d5027610b8013010e558c02186fd190e4d6404f9385057619cc03bc143002d01ce032805100b6085c9ac844f270a0a2c00980430dfa5c3404580870aae0b94530852500d6295c6438a5d00ea06fc06786bf049901ae1ea805a80cb016c10b801300861bf4b86806505ca0f84511406580b6085c00980430dfa5c349c282bb26b2021c0328c872ac64e0c240845f029e062c02285d71641019602d82170026010c37e970d270a0aec0328b2107aa2c92032c01300ca016c10b801300861bf4b86820301160d3cab1812103e1016e10b93850026010c15d828b0dfa5c3404580870aae0314035805b00e604ac080818102fe1b7c03b83d7020d01de0808c8700ee07d43844073842e004c02186fd2e1a4e1415d806b00b6022c043855700a207740ab8159190e05fc36f81bf0e4d01ae10b93850516004c02186fd2e1a0aec043855700e601ac0ee8157034a321c0bf8275013901ce10b93850516004c02186fd2e1a0aec0438557025606840bf87bf04ea041c643807680d7022c00980870aae031c0388073015a065436f87c3190e01aa063c217270a004c02182bb0dfa022c0438557018e02cc36f87c30722065a063c151042e4e1414580130116155c05f80ad0dbe314c24980a0817f05fc0db81150ead022eb85808b0026010c06381330026021c256804300020b040a980e68003004c04384ad008602fc07284db0a1609040cc812d0001039600982070655031e0458013018e085407280e7921e070a072c0130042010c06d80e88003004c4878000802b004c0218015028a075a063c1cf0117004c043970b0116085c9c2801300860b1cb8580c70026085c9ac80bb2ac64e1402182c72e16080c04f93830f36117c19b83fd002e036c0e9872a819f1b942f285d1291d031e050884f159502e611b80b5802608d204cc01308c61822049c1a3067a068c104822120c5018e11c80c7003100de11e80b5003100ae01b86f700560aec15e8189070a57949cf86772646018c14488b32d02046201bc02b057600dc15e95e50e0100de049802b0576006415e95e502ba018c08f8385016a00dca3381cf05f20fe44ca81f8812700ac15d82bf0c1100ae04c80eb02be1b1c143802b0132073c075815f0d8e0a1cac6809300263314036409987ea04f2036c22900d3)) (q (ReplayFast.packedGroup 6 0x13641b78337059200141cc801b002a0d040018055007a067c1094015802a008c20a80168037008401f8415003501b60dd8084805b081404c4019805a006202cc05900d901ae0368205010101260dd804880cf22540364005800a1c5202ec11b00d9016e4588018809f01b41398018809b243c03640478cce01b2021c23d003100fe00c800505b500f60ed80188077064403640398466006201ac20505ad00ce0e3806c806300148ab4029800a442a012c0050365008e002904880430014828401f800a3eda00dc0052291005e0029138802b00148a04011800a4562007c005224100360e88005800a00640068199008e00340cc80050086006400a8021001e00440f98025044e0074014916a802b00340cc80050086006400b810d007a00ec00a801b01fa024c07d401b802e4d640068017021a00ec0cc82592e16085c03c8895002200d446a8244802b001400c8175002a01ac0078011045a48e490e81050191005e089800d800a00640068017004e50ac0264017801a001400b80b500b5005e00680b9000a003406d8043002e015c0f781af0705005e006801706de00ca00bc005001a036c02182b3000a006415681710046022c0d5812511d20d241c5400d800a006402380050086006400680210be6003c02780f4801b005cb8580050086006402e82591342007c17c80fd07f203ec018800d01a20ca4024827d003614cc033831f2e0d00c6002801900ba005c07e825913420fe406e80cb00625c2c106803e803f017400280432e1614f400f806125c61d0c3d280790022023c01c407980c2001400c82210962020c39180ec80bb005c0028098802f0014021853d003205d400a800f045a3fdc0d780172ae5013e11392de802f1d0c3d28016809b086c03d82ac808f009ca1581748073004401c88e8802f007c0028043003205d4b8180168043086c010403f860623b200bc005003200dc0ba801504f200443d5884c800b001406d935901b6035410b8061061200fa002c0050d5e00140138017048e08acab182050642136426e850f0c5a090401b8401008e07849ac81cf270617e4227811309020e6424f807d009a017407a8525009e0f844dc8a4907d6292a023c24700c2020c03c8184802f001c009820504860c84a1584f5006e1fd40f682ed039e02140b38262800b01fc0098087048e14f41028223003e05ac39d87a9000a4d6400382230026021c9c184f1002e063432b8fc320361edc10e4005802601fc10b806101ea021cb85824704460014b8183db014500160fb8bc7008e005c025814d066e26542718004811f5a1401a834902c501fe123970b00fe4e140f0800706de004c10293592706113c1c28481093e053c00b80c52a7e01143bf81cf00da0124171858f011a0004048408d87ce01340478ba880ff0184123803f00f3321c10b81c90b4e51f498e807f02ba04c423c86cd0152058203bc0f517960f84523404780fe011c4874075839e01b6046806d002601d403b8457008901de036821700ee078400c85e7011a010cb85801300ea182422b80c516f6156c03c408d811a085c03b81e100860064015970b0026001c04a93850c12022413b81ff01b6026a04ac06d042e01dc0f080190bd201d2036d70b00d901de03b808d81ea28e41f08b7a80ef004c03b408580024f3c0669411096a1b2417d82d70466076c4358449106e01f604488390c72015a03bc00700ee4d6403e8a61015a0f84610407d88be01d4042807d0255021602b85e501c20294249885d10c2212c3978ee702ae296c39a8a5480fb288c1f08afc80ef30340a483e114a501be163801880db015c5bf406b840200d2021c0130085016e11f805a80c3003410b405d802607845d98c0117ee2e945f8864b01f22fea029c06d2e26018a025c333002d010600080890352089441b400d80a601040e780570c5e00340dd800100c2012c8dc883b0a4a00d431c807d00de01749e781e480bb015c00091b9107600d431c807d00de01ac10282370432063c046805d229e10fc8c1405d800208640c78057107600d431c807d00ee50ac02e4077835e01da037c23300dd01f6000814b00f206bc0f7406faa725024a94406b813a440a025c061001a000406f8061001a025402b863f0c7650ac025406180a601040068061021a05dc136406180a62074020810d04da1b2c25e405380ae0104030805300d5018600083770629014e0c382228083044c020404b800223dc8ac4041813e015c0008041107220dca158126808300340008060801b073c00680410552012a020c013001a021402080c50b3e014cb8b873301dd014e1ac859e801b00340428053014e0104062805704260f7c98e801300fa0d6cb8b86a501610036006804b80260112006c0570c5e01bc0208035018a003402b80a70c5e01bc0208637039a0472006c0a7018a015c317806f010a0b443c8875900961e5441981bb000205ec0b2858b0bba178c05b873b260616240068179230d02de02b85e30bce021406283df0c5e01bc16887910eb21e5c38f872f014e0f6402980410dca02dc05d817d121e3484b8b81f0817706dc1df81b4816f01440dc840b27c50216053804100ae18bc03780c5151e004c02282a9006a02140b285e51549021644d8791107e1e64009804505ba031437286330b5a045c04283591452092c55240a78026) (q (ReplayFast.packedGroup 4 0x1d49c280650092117c002806f00ae5c2c009800b018a02842f28001070a0224449810a8017000c02b800100ea156c00583850062007c29281ea8017017c001400581ea00140058a4107b6290a005c0f507be0f845e34005800603d403a800b0dc2117c2c7844f05c60194b8580050bb600345278a41147a29242928122801b000c9c2807500de0f9c00580050072176c07a86e108be163c032970b00e2054403b8493279e00341f08ba9092e2f32006c0f50dc22ecc5fb8ba50cbe12da005c00301ea004c52883e101ed001607a970b000a293c5208a470bca1494008400581b6000c9c2806f07ce01d407a858f00ee124c370845f089e0b8c03280430802001424f83e10119000e00180070026202448d801d001604dc014800d001e5c2c1a4806a8017000c00380131012246c06d806108c600bc1f380af0419000e030970b0006016c0038013026e013c09a801500320fcc09c815d089609ac00b800b0d79006602d804f28ce0064034806300a6173c02386d100b90066003801305aa025c02e40158e46019c09d80590076014a001c463002a117ca1580db00d20064001401580c2004c22f8007002e04dc00a804d0095005e2f58083176e2f4c0228bcb179a167c055401581b204dc0198513088e04e40394003806e091c19080270d5e) (ReplayFast.packedGroup 2 0xc9ac8003000a000406d800700264e1401a802b005a07fc020400580064d6400080db2e16004c003802d07ce034c00480af01ad00060019359000601d49c2806f05160194b858013000a01b400080f7038201c41f080b3020205fc02881150eae0092000c0032e16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35339 : (runProg 6 (evenMask 217) (s35339,get4 s35339 0) p35339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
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
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h68 h76 h84 h86 h88 h104 h106 h112 h116
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u76 (R u68 Z175 68) 76) 84)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35339 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3749,Z6987,(R u1 Z3 1)⟩,⟨Z1286,Z4674,(R (R Z7649 u92 92) u116 116),Z1286⟩,⟨(R Z2133 u106 106),(R Z5417 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3004,(R Z6091 u116 116),Z3004,Z3004⟩⟩,⟨⟨(R (R Z349 u67 67) u72 72),(R Z3994 u72 72),Z7105,(R (R Z349 u67 67) u72 72)⟩,⟨Z1494,(R Z4836 u72 72),Z7744,Z1494⟩,⟨Z2348,Z5580,Z2348,Z2348⟩,⟨Z3198,(R Z6270 u83 83),Z3198,Z3198⟩⟩,⟨⟨Z688,(R Z4290 u86 86),(R Z7218 u82 82),Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5095 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R Z5725 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,Z6511,Z3318,Z3318⟩⟩,⟨⟨Z1027,Z4494,(R Z7387 u83 83),Z1027⟩,⟨Z1933,(R Z5327 u86 86),Z1933,Z1933⟩,⟨(R Z2803 u86 86),(R Z5820 u106 106),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3589,Z6698,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,Z7012,(R u1 Z41 1)⟩,⟨Z1302,(R (R Z4752 u72 72) u86 86),(R Z7674 u92 92),Z1302⟩,⟨Z2153,(R Z5472 u100 100),Z2153,Z2153⟩,⟨(R u127 Z3051 127),Z6135,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4032 u72 72),Z7123,(R u65 Z447 65)⟩,⟨Z1511,(R (R Z4859 u72 72) u100 100),(R Z7766 u116 116),Z1511⟩,⟨(R u112 Z2377 112),(R Z5609 u100 100),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3222,Z6315,Z3222,Z3222⟩⟩,⟨⟨Z715,Z4334,(R Z7243 u82 82),Z715⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),(R Z5128 u100 100),(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z5753 u100 100),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3412,Z6547,Z3412,Z3412⟩⟩,⟨⟨Z1082,Z4536,Z7438,Z1082⟩,⟨Z1959,(R (R Z5345 u86 86) u106 106),Z1959,Z1959⟩,⟨(R u127 Z2847 127),(R Z5850 u106 106),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3635,Z6899,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3848,(R Z7040 u82 82),(R u65 Z233 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R (R Z4789 u72 72) u86 86) u100 100),Z7691,(R (R Z1340 u82 82) u92 92)⟩,⟨Z2229,Z5521,Z2229,Z2229⟩,⟨Z3092,(R Z6174 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z497 76),Z4154,Z7143,(R u76 Z497 76)⟩,⟨Z1532,(R Z4881 u72 72),Z7814,Z1532⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),(R Z5653 u100 100),(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,⟨(R u63 Z3242 63),Z6418,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4386,(R Z7264 u82 82),(R u15 Z741 15)⟩,⟨(R u40 Z1824 40),(R (R Z5150 u100 100) u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2719 49),(R (R Z5772 u100 100) u106 106),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,Z6599,Z3493,Z3493⟩⟩,⟨⟨(R Z1151 u24 24),(R Z4578 u100 100),(R Z7567 u92 92),(R Z1151 u24 24)⟩,⟨Z2016,(R Z5370 u86 86),Z2016,Z2016⟩,⟨(R u49 Z2921 49),Z5923,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3690,(R Z6927 u83 83),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z282,Z3878,(R Z7067 u83 83),Z282⟩,⟨Z1407,(R Z4812 u72 72),(R Z7724 u116 116),Z1407⟩,⟨(R u76 Z2278 76),(R Z5548 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3137 63),(R (R Z6222 u82 82) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4258 u86 86),Z7172,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4903 u72 72),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),Z5693,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),(R Z6459 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4448,(R Z7296 u83 83),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z5175 u106 106),Z1911,Z1911⟩,⟨Z2773,Z5795,Z2773,Z2773⟩,⟨Z3540,Z6667,Z3540,Z3540⟩⟩,⟨⟨Z1247,Z4628,Z7626,Z1247⟩,⟨(R u40 Z2049 40),(R Z5388 u86 86),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2972,(R Z6054 u92 92),Z2972,Z2972⟩,⟨Z3724,Z6969,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3767,Z6991,(R u1 Z8 1)⟩,⟨Z1290,Z4692,(R Z7655 u92 92),Z1290⟩,⟨Z2140,(R Z5433 u100 100),Z2140,Z2140⟩,⟨(R Z3014 u106 106),Z6099,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z406,(R Z4008 u72 72),(R Z7109 u92 92),Z406⟩,⟨Z1499,(R (R Z4842 u72 72) u106 106),Z7754,Z1499⟩,⟨Z2356,Z5587,Z2356,Z2356⟩,⟨Z3202,(R Z6278 u83 83),Z3202,Z3202⟩⟩,⟨⟨Z692,(R Z4302 u86 86),(R Z7226 u82 82),Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5104,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R Z5733 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,Z6519,Z3325,Z3325⟩⟩,⟨⟨Z1044,Z4510,(R Z7397 u83 83),Z1044⟩,⟨(R u40 Z1937 40),(R Z5331 u86 86),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2808 63),Z5825,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3596,(R Z6706 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,Z7022,(R u1 Z45 1)⟩,⟨Z1306,(R (R Z4758 u72 72) u100 100),(R Z7678 u92 92),Z1306⟩,⟨Z2157,(R Z5489 u106 106),Z2157,Z2157⟩,⟨(R u127 Z3062 127),Z6147,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R Z4044 u72 72),Z7127,Z455⟩,⟨Z1515,(R (R Z4863 u72 72) u100 100),Z7775,Z1515⟩,⟨Z2384,(R Z5614 u100 100),Z2384,Z2384⟩,⟨Z3226,Z6330,Z3226,Z3226⟩⟩,⟨⟨(R Z719 u80 80),(R Z4342 u106 106),(R Z7247 u82 82),(R Z719 u80 80)⟩,⟨Z1786,Z5135,Z1786,Z1786⟩,⟨(R Z2669 u20 20),(R Z5758 u100 100),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3451,(R Z6558 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z1086,Z4548,Z7442,Z1086⟩,⟨Z1969,(R (R Z5353 u86 86) u100 100),Z1969,Z1969⟩,⟨Z2855,Z5855,Z2855,Z2855⟩,⟨Z3642,(R (R Z6905 u82 82) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z244,Z3859,(R Z7044 u82 82),Z244⟩,⟨Z1349,(R (R Z4793 u72 72) u86 86),Z7696,Z1349⟩,⟨(R Z2238 u111 111),Z5531,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3096,(R Z6190 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z531 15),(R Z4162 u106 106),Z7158,(R u15 Z531 15)⟩,⟨Z1539,(R (R Z4886 u72 72) u106 106),Z7836,Z1539⟩,⟨(R u49 Z2510 49),Z5662,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),Z6431,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4404,(R (R Z7280 u82 82) u116 116),(R u79 Z751 79)⟩,⟨Z1832,(R Z5155 u100 100),Z1832,Z1832⟩,⟨(R u113 Z2733 113),(R Z5777 u100 100),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,Z6615,Z3500,Z3500⟩⟩,⟨⟨(R u88 Z1159 88),Z4590,(R Z7576 u92 92),(R u88 Z1159 88)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5374 u86 86) u100 100),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u113 Z2940 113),Z5947,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3696,Z6935,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z3882,Z7072,(R (R Z298 u66 66) u86 86)⟩,⟨Z1447,(R Z4817 u72 72),Z7728,Z1447⟩,⟨Z2318,Z5556,Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R Z6230 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4263 u86 86),(R (R Z7190 u82 82) u92 92),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5077 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R Z5709 u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z6475 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z887 u20 20),Z4466,(R Z7331 u83 83),(R Z887 u20 20)⟩,⟨Z1920,Z5180,Z1920,Z1920⟩,⟨Z2777,(R Z5800 u106 106),Z2777,Z2777⟩,⟨Z3555,Z6674,Z3555,Z3555⟩⟩,⟨⟨Z1259,Z4644,(R Z7633 u92 92),Z1259⟩,⟨Z2083,(R Z5396 u86 86),Z2083,Z2083⟩,⟨Z2981,Z6063,Z2981,Z2981⟩,⟨Z3729,(R Z6973 u92 92),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,Z6997,(R u1 Z18 1)⟩,⟨Z1294,Z4704,(R Z7659 u92 92),Z1294⟩,⟨Z2144,Z5451,Z2144,Z2144⟩,⟨Z3018,Z6110,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z420 1),(R Z4016 u72 72),(R Z7114 u92 92),(R u1 Z420 1)⟩,⟨Z1503,(R Z4850 u72 72),Z7758,Z1503⟩,⟨Z2366,Z5596,Z2366,Z2366⟩,⟨Z3211,(R Z6290 u83 83),Z3211,Z3211⟩⟩,⟨⟨Z696,(R Z4310 u86 86),(R (R Z7232 u82 82) u92 92),Z696⟩,⟨Z1723,Z5113,Z1723,Z1723⟩,⟨(R (R Z2593 u82 82) u116 116),Z5738,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3375,Z6527,Z3375,Z3375⟩⟩,⟨⟨Z1063,Z4518,Z7422,Z1063⟩,⟨Z1941,(R Z5337 u86 86),Z1941,Z1941⟩,⟨(R u63 Z2820 63),Z5835,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3615,(R Z6884 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3828,Z7029,(R u1 Z200 1)⟩,⟨Z1320,(R Z4763 u72 72),(R (R Z7682 u92 92) u116 116),Z1320⟩,⟨Z2210,Z5506,Z2210,Z2210⟩,⟨Z3073,Z6155,Z3073,Z3073⟩⟩,⟨⟨(R Z480 u12 12),Z4130,Z7132,(R Z480 u12 12)⟩,⟨Z1519,(R Z4868 u72 72),(R Z7788 u116 116),Z1519⟩,⟨Z2394,Z5619,Z2394,Z2394⟩,⟨(R u63 Z3232 63),(R Z6338 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4358,(R Z7253 u82 82),(R u15 Z726 15)⟩,⟨(R Z1812 u100 100),Z5140,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2673 u20 20),(R Z5762 u100 100),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3458,Z6566,Z3458,Z3458⟩⟩,⟨⟨Z1096,(R Z4556 u100 100),(R Z7450 u116 116),Z1096⟩,⟨(R Z1973 u104 104),(R Z5360 u86 86),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u40 Z2871 40),Z5866,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3651,(R Z6911 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z261,Z3864,(R (R Z7050 u82 82) u116 116),Z261⟩,⟨Z1364,(R (R Z4798 u72 72) u86 86),Z7707,Z1364⟩,⟨Z2244,Z5539,Z2244,Z2244⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6202 u82 82),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z550 79),Z4172,Z7162,(R u79 Z550 79)⟩,⟨(R Z1548 u86 86),(R Z4891 u72 72),(R Z7841 u116 116),(R Z1548 u86 86)⟩,⟨(R u49 Z2518 49),(R Z5666 u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),Z6442,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4420,(R Z7286 u82 82),(R u15 Z760 15)⟩,⟨Z1892,Z5160,Z1892,Z1892⟩,⟨(R u113 Z2744 113),(R Z5782 u100 100),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3519,Z6623,Z3519,Z3519⟩⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),Z4600,Z7587,(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z2033 40),(R (R Z5379 u86 86) u100 100),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2952 113),(R Z6034 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3703,Z6940,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z3895 u72 72),Z7081,(R u15 Z308 15)⟩,⟨Z1468,(R Z4821 u72 72),Z7732,Z1468⟩,⟨Z2328,Z5564,Z2328,Z2328⟩,⟨(R u127 Z3166 127),(R Z6242 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4272 u86 86),(R Z7196 u82 82),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),(R (R Z5081 u86 86) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2538 113),(R Z5714 u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),(R Z6486 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z935,(R Z4474 u100 100),(R (R Z7341 u83 83) u92 92),Z935⟩,⟨(R u40 Z1925 40),Z5192,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2782,Z5805,Z2782,Z2782⟩,⟨Z3561,Z6682,Z3561,Z3561⟩⟩,⟨⟨Z1265,(R Z4654 u106 106),(R (R Z7640 u92 92) u116 116),Z1265⟩,⟨Z2105,(R (R Z5401 u86 86) u106 106),Z2105,Z2105⟩,⟨Z2987,Z6071,Z2987,Z2987⟩,⟨Z3735,(R Z6978 u92 92),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3797,(R Z7006 u116 116),(R u65 Z31 65)⟩,⟨Z1298,Z4724,(R (R Z7664 u92 92) u116 116),Z1298⟩,⟨Z2148,(R Z5465 u100 100),Z2148,Z2148⟩,⟨(R u63 Z3037 63),Z6126,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4024 u72 72) u106 106),Z7118,(R u65 Z437 65)⟩,⟨Z1507,(R Z4854 u72 72),Z7762,Z1507⟩,⟨(R Z2370 u48 48),(R Z5601 u106 106),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3215,(R Z6303 u92 92),Z3215,Z3215⟩⟩,⟨⟨Z704,Z4322,(R (R Z7237 u82 82) u92 92),Z704⟩,⟨Z1735,(R Z5120 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2609 49),Z5744,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3392,Z6535,Z3392,Z3392⟩⟩,⟨⟨(R Z1072 u86 86),(R Z4526 u106 106),(R (R Z7431 u92 92) u116 116),(R Z1072 u86 86)⟩,⟨Z1955,(R Z5341 u86 86),Z1955,Z1955⟩,⟨(R u127 Z2837 127),(R Z5842 u106 106),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3619,Z6891,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3832,(R Z7034 u116 116),(R u65 Z225 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z4784 u72 72) u86 86),(R (R Z7686 u92 92) u116 116),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2218,(R Z5511 u100 100),Z2218,Z2218⟩,⟨Z3086,Z6163,Z3086,Z3086⟩⟩,⟨⟨(R Z485 u12 12),Z4142,Z7136,(R Z485 u12 12)⟩,⟨Z1525,(R Z4875 u72 72),Z7796,Z1525⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5638,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z6347,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4368,(R Z7259 u82 82),(R u15 Z734 15)⟩,⟨(R u40 Z1819 40),Z5146,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2706 49),(R Z5767 u100 100),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,Z6583,Z3467,Z3467⟩⟩,⟨⟨(R Z1102 u24 24),(R (R Z4564 u100 100) u106 106),Z7481,(R Z1102 u24 24)⟩,⟨Z1977,(R Z5364 u86 86),Z1977,Z1977⟩,⟨(R u88 Z2900 88),Z5879,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3666,(R Z6916 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z267,Z3874,(R Z7057 u83 83),Z267⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z4806 u72 72) u106 106),Z7711,(R (R Z1392 u83 83) u92 92)⟩,⟨(R Z2263 u48 48),(R Z5543 u100 100),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6214 u82 82),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),Z4184,(R Z7167 u116 116),(R u76 (R u68 Z600 68) 76)⟩,⟨(R Z1552 u86 86),(R Z4896 u72 72),Z7848,(R Z1552 u86 86)⟩,⟨(R u113 Z2525 113),Z5679,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),Z6447,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4430 u100 100),(R (R Z7291 u82 82) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R Z5165 u106 106),Z1897,Z1897⟩,⟨Z2767,(R Z5789 u106 106),Z2767,Z2767⟩,⟨Z3528,Z6655,Z3528,Z3528⟩⟩,⟨⟨Z1236,Z4616,Z7611,Z1236⟩,⟨(R u40 Z2040 40),(R (R Z5383 u86 86) u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2958 113),Z6042,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3715,Z6945,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z3978 u72 72),Z7101,(R u15 Z320 15)⟩,⟨Z1480,(R Z4827 u72 72),(R Z7738 u116 116),Z1480⟩,⟨(R Z2343 u111 111),(R Z5571 u106 106),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3194,(R Z6255 u83 83),Z3194,Z3194⟩⟩,⟨⟨Z669,(R Z4280 u86 86),(R Z7201 u82 82),Z669⟩,⟨(R u88 Z1647 88),(R Z5086 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2543 49),(R Z5718 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6494,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R Z940 u20 20),Z4482,(R Z7356 u83 83),(R Z940 u20 20)⟩,⟨Z1929,(R Z5316 u86 86),Z1929,Z1929⟩,⟨Z2796,Z5815,Z2796,Z2796⟩,⟨Z3579,(R Z6690 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z1280,(R Z4664 u106 106),(R Z7644 u92 92),Z1280⟩,⟨Z2121,(R Z5409 u86 86),Z2121,Z2121⟩,⟨Z2991,Z6083,Z2991,Z2991⟩,⟨Z3742,Z6982,Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z6988,(R u1 Z4 1)⟩,⟨Z1287,Z4676,(R Z7650 u92 92),Z1287⟩,⟨(R Z2134 u106 106),(R Z5424 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3009,Z6094,Z3009,Z3009⟩⟩,⟨⟨(R u40 Z357 40),(R Z3998 u72 72),Z7106,(R u40 Z357 40)⟩,⟨Z1495,(R Z4837 u72 72),(R Z7745 u116 116),Z1495⟩,⟨Z2353,Z5584,Z2353,Z2353⟩,⟨Z3199,(R Z6271 u83 83),Z3199,Z3199⟩⟩,⟨⟨Z689,(R Z4292 u86 86),(R Z7222 u82 82),Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5099,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),Z5726,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,Z6514,Z3320,Z3320⟩⟩,⟨⟨Z1032,Z4496,(R Z7390 u83 83),Z1032⟩,⟨Z1934,(R Z5328 u86 86),Z1934,Z1934⟩,⟨(R Z2804 u86 86),(R Z5821 u106 106),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3591,Z6699,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R Z7013 u116 116),(R u1 Z42 1)⟩,⟨Z1303,(R Z4753 u72 72),(R (R Z7675 u92 92) u116 116),Z1303⟩,⟨Z2154,(R Z5474 u106 106),Z2154,Z2154⟩,⟨(R u127 Z3056 127),Z6138,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4038 u72 72),Z7124,(R u65 Z449 65)⟩,⟨Z1512,(R (R Z4860 u72 72) u100 100),(R Z7767 u116 116),Z1512⟩,⟨(R u112 Z2378 112),(R (R Z5610 u100 100) u106 106),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3223,Z6319,Z3223,Z3223⟩⟩,⟨⟨Z716,Z4336,(R Z7244 u82 82),Z716⟩,⟨(R (R Z1763 u66 66) u106 106),Z5129,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2655,(R (R Z5754 u100 100) u106 106),Z2655,Z2655⟩,⟨Z3417,Z6550,Z3417,Z3417⟩⟩,⟨⟨Z1083,Z4542,Z7439,Z1083⟩,⟨Z1960,(R Z5349 u86 86),Z1960,Z1960⟩,⟨(R u127 Z2849 127),(R Z5851 u106 106),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3637,Z6900,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3849,(R (R Z7041 u82 82) u92 92),(R u65 Z237 65)⟩,⟨Z1341,(R (R Z4790 u72 72) u86 86),Z7692,Z1341⟩,⟨Z2230,(R Z5525 u106 106),Z2230,Z2230⟩,⟨Z3093,(R Z6175 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R (R Z510 u66 66) u106 106),Z4156,Z7144,(R (R Z510 u66 66) u106 106)⟩,⟨Z1533,(R Z4882 u72 72),Z7817,Z1533⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),Z5654,(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,⟨(R u63 Z3244 63),Z6419,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4390,(R Z7271 u82 82),(R u79 Z747 79)⟩,⟨Z1826,(R Z5151 u100 100),Z1826,Z1826⟩,⟨(R u113 Z2727 113),(R (R Z5773 u100 100) u106 106),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,Z6607,Z3495,Z3495⟩⟩,⟨⟨(R Z1153 u24 24),(R Z4584 u100 100),(R Z7568 u92 92),(R Z1153 u24 24)⟩,⟨Z2022,(R Z5371 u86 86),Z2022,Z2022⟩,⟨(R u49 Z2927 49),Z5931,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3691,(R Z6930 u83 83),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u86 86),Z3879,Z7069,(R (R (R Z294 u66 66) u72 72) u86 86)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z4813 u72 72),Z7725,(R (R Z1415 u12 12) u20 20)⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z5549 u100 100),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨(R u63 Z3140 63),(R (R Z6223 u82 82) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4259 u86 86),(R (R Z7173 u82 82) u83 83),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5074 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z5699,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z6462 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4452,(R Z7297 u83 83),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R Z5176 u106 106),Z1912,Z1912⟩,⟨Z2774,(R Z5796 u106 106),Z2774,Z2774⟩,⟨Z3542,Z6669,Z3542,Z3542⟩⟩,⟨⟨Z1248,Z4630,Z7629,Z1248⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z5389 u86 86),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z2976,Z6058,Z2976,Z2976⟩,⟨Z3725,Z6970,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3769,Z6992,(R u1 Z9 1)⟩,⟨Z1291,Z4698,(R Z7656 u92 92),Z1291⟩,⟨Z2141,(R Z5436 u106 106),Z2141,Z2141⟩,⟨(R Z3015 u106 106),(R Z6102 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4010 u72 72) u100 100),(R Z7110 u92 92),(R u1 Z408 1)⟩,⟨Z1500,(R Z4846 u72 72),Z7755,Z1500⟩,⟨Z2357,Z5589,Z2357,Z2357⟩,⟨Z3203,(R (R Z6282 u83 83) u116 116),Z3203,Z3203⟩⟩,⟨⟨Z693,(R Z4304 u86 86),(R (R Z7227 u82 82) u92 92),Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5105 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),(R Z5735 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,(R Z6522 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z1046,Z4512,(R Z7411 u92 92),Z1046⟩,⟨(R u40 Z1938 40),(R Z5332 u86 86),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u63 Z2811 63),Z5826,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3602,(R Z6707 u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R Z7024 u116 116),(R u1 Z102 1)⟩,⟨Z1307,(R Z4759 u72 72),(R (R Z7679 u92 92) u116 116),Z1307⟩,⟨Z2159,(R Z5491 u106 106),Z2159,Z2159⟩,⟨(R u127 Z3063 127),Z6150,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R Z4046 u72 72),Z7128,Z459⟩,⟨Z1516,(R (R Z4865 u72 72) u100 100),Z7782,Z1516⟩,⟨(R u112 Z2388 112),(R Z5615 u100 100),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3227,Z6331,Z3227,Z3227⟩⟩,⟨⟨(R Z720 u80 80),(R Z4344 u106 106),(R Z7248 u82 82),(R Z720 u80 80)⟩,⟨Z1788,Z5137,Z1788,Z1788⟩,⟨(R Z2670 u20 20),(R Z5759 u100 100),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3452,(R Z6559 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z1093,Z4550,Z7443,Z1093⟩,⟨Z1970,(R Z5354 u86 86),Z1970,Z1970⟩,⟨Z2859,Z5856,Z2859,Z2859⟩,⟨Z3644,(R Z6906 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z247,Z3860,(R Z7047 u82 82),Z247⟩,⟨Z1355,(R (R Z4794 u72 72) u86 86),Z7700,Z1355⟩,⟨(R Z2240 u111 111),(R Z5532 u100 100),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3097,(R Z6194 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4164 u106 106),Z7159,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1542,(R (R Z4887 u72 72) u106 106),(R Z7837 u116 116),Z1542⟩,⟨(R u49 Z2511 49),(R Z5663 u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),Z6434,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4410,(R Z7282 u82 82),(R u79 Z752 79)⟩,⟨(R u40 Z1835 40),(R Z5156 u100 100),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2738 113),(R Z5778 u100 100),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,(R Z6618 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z1171,Z4592,(R Z7577 u92 92),Z1171⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R (R Z5375 u86 86) u100 100) u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u113 Z2943 113),Z5951,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3697,Z6936,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u86 86),Z3883,Z7073,(R (R (R Z299 u66 66) u72 72) u86 86)⟩,⟨Z1452,(R Z4818 u72 72),Z7729,Z1452⟩,⟨Z2319,Z5557,Z2319,Z2319⟩,⟨(R u127 Z3154 127),(R Z6231 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4266 u86 86),(R Z7191 u82 82),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5078 u86 86) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),(R (R Z5710 u100 100) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z6478 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z888 u20 20),Z4468,(R (R Z7332 u83 83) u92 92),(R Z888 u20 20)⟩,⟨Z1922,Z5184,Z1922,Z1922⟩,⟨Z2778,(R Z5801 u106 106),Z2778,Z2778⟩,⟨Z3557,Z6675,Z3557,Z3557⟩⟩,⟨⟨Z1260,Z4646,(R Z7635 u92 92),Z1260⟩,⟨Z2084,(R (R Z5397 u86 86) u106 106),Z2084,Z2084⟩,⟨Z2983,Z6066,Z2983,Z2983⟩,⟨Z3730,(R Z6974 u92 92),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R Z6998 u116 116),(R u65 Z28 65)⟩,⟨Z1295,Z4706,(R Z7661 u92 92),Z1295⟩,⟨Z2145,(R Z5454 u100 100),Z2145,Z2145⟩,⟨(R u63 Z3023 63),Z6111,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4018 u72 72),(R (R Z7115 u92 92) u116 116),(R u1 Z423 1)⟩,⟨Z1504,(R Z4851 u72 72),Z7759,Z1504⟩,⟨Z2367,Z5597,Z2367,Z2367⟩,⟨Z3212,Z6298,Z3212,Z3212⟩⟩,⟨⟨Z697,(R Z4312 u86 86),(R (R Z7233 u82 82) u92 92),Z697⟩,⟨Z1729,Z5114,Z1729,Z1729⟩,⟨Z2594,Z5740,Z2594,Z2594⟩,⟨Z3376,Z6530,Z3376,Z3376⟩⟩,⟨⟨Z1064,Z4520,(R Z7423 u92 92),Z1064⟩,⟨Z1942,(R Z5338 u86 86),Z1942,Z1942⟩,⟨(R u63 Z2823 63),Z5836,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3616,Z6886,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3829,Z7030,(R u1 Z201 1)⟩,⟨Z1321,(R Z4765 u72 72),(R Z7683 u92 92),Z1321⟩,⟨Z2212,Z5507,Z2212,Z2212⟩,⟨Z3079,(R Z6158 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R Z482 u12 12),Z4134,Z7133,(R Z482 u12 12)⟩,⟨Z1520,(R (R Z4869 u72 72) u106 106),Z7790,Z1520⟩,⟨(R Z2399 u106 106),Z5626,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3233 63),(R Z6339 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4362,(R (R Z7254 u82 82) u116 116),(R u15 Z730 15)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5141 u106 106),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2700,(R Z5763 u100 100),Z2700,Z2700⟩,⟨Z3460,Z6567,Z3460,Z3460⟩⟩,⟨⟨(R Z1097 u24 24),(R Z4558 u100 100),Z7451,(R Z1097 u24 24)⟩,⟨(R Z1974 u104 104),(R Z5361 u86 86),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u40 Z2876 40),Z5867,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3661,(R Z6912 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z262,Z3866,(R Z7051 u82 82),Z262⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z4801 u72 72),Z7708,(R (R Z1388 u83 83) u92 92)⟩,⟨Z2245,Z5540,Z2245,Z2245⟩,⟨(R Z3120 u92 92),(R Z6203 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z557 79),Z4178,(R Z7164 u116 116),(R u79 Z557 79)⟩,⟨Z1549,(R Z4892 u72 72),Z7842,Z1549⟩,⟨(R u49 Z2521 49),(R Z5669 u100 100),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3256 127),Z6443,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4422,(R (R Z7287 u82 82) u116 116),(R u15 Z761 15)⟩,⟨Z1893,Z5162,Z1893,Z1893⟩,⟨(R u113 Z2745 113),(R Z5786 u100 100),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3521,Z6626,Z3521,Z3521⟩⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),Z4604,Z7591,(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u40 Z2034 40),(R (R Z5380 u86 86) u100 100),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2953 113),(R Z6035 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3704,Z6941,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z3911 u86 86),(R Z7095 u92 92),(R u15 Z309 15)⟩,⟨Z1470,(R Z4823 u72 72),Z7735,Z1470⟩,⟨Z2329,(R Z5567 u106 106),Z2329,Z2329⟩,⟨Z3175,(R (R Z6246 u83 83) u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4274 u86 86) u100 100),(R Z7197 u82 82),(R u79 Z658 79)⟩,⟨Z1629,(R Z5082 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2540 113),(R Z5715 u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R Z6487 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z936,(R Z4476 u100 100),(R Z7349 u83 83),Z936⟩,⟨(R u40 Z1926 40),(R Z5313 u86 86),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2790,Z5806,Z2790,Z2790⟩,⟨Z3566,Z6683,Z3566,Z3566⟩⟩,⟨⟨Z1267,(R Z4656 u106 106),(R Z7641 u92 92),Z1267⟩,⟨Z2107,(R (R Z5402 u86 86) u106 106),Z2107,Z2107⟩,⟨Z2988,Z6078,Z2988,Z2988⟩,⟨Z3737,(R (R Z6979 u92 92) u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3799,Z7007,(R u65 Z32 65)⟩,⟨Z1299,Z4726,(R Z7665 u92 92),Z1299⟩,⟨Z2150,(R (R Z5466 u100 100) u106 106),Z2150,Z2150⟩,⟨(R u127 Z3045 127),Z6130,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4026 u72 72),Z7119,(R u65 Z440 65)⟩,⟨Z1508,(R Z4856 u72 72),(R Z7763 u116 116),Z1508⟩,⟨(R Z2372 u48 48),Z5605,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3217,Z6306,Z3217,Z3217⟩⟩,⟨⟨Z705,Z4326,(R Z7238 u82 82),Z705⟩,⟨Z1736,Z5121,Z1736,Z1736⟩,⟨(R u49 Z2610 49),Z5750,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3393,Z6538,Z3393,Z3393⟩⟩,⟨⟨(R Z1074 u86 86),(R Z4528 u106 106),(R Z7432 u92 92),(R Z1074 u86 86)⟩,⟨Z1956,(R (R Z5342 u86 86) u100 100),Z1956,Z1956⟩,⟨(R u127 Z2840 127),(R Z5844 u106 106),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3620,Z6895,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3842,(R Z7035 u116 116),(R u65 Z226 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z4786 u72 72) u86 86),(R Z7687 u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2219,(R Z5514 u106 106),Z2219,Z2219⟩,⟨Z3087,Z6166,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z486 76),Z4146,Z7139,(R u76 Z486 76)⟩,⟨Z1527,(R (R Z4876 u72 72) u106 106),(R Z7805 u116 116),Z1527⟩,⟨(R u112 Z2492 112),Z5640,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u63 Z3238 63),Z6406,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4370,(R Z7261 u82 82),(R u15 Z737 15)⟩,⟨Z1820,Z5147,Z1820,Z1820⟩,⟨(R u49 Z2707 49),(R (R Z5768 u100 100) u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3488,Z6587,Z3488,Z3488⟩⟩,⟨⟨Z1129,(R Z4568 u100 100),Z7485,Z1129⟩,⟨(R u40 Z1978 40),(R Z5365 u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z2906 u104 104) u116 116),Z5903,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3668,(R Z6917 u83 83),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z268,Z3875,(R Z7058 u83 83),Z268⟩,⟨Z1395,(R Z4807 u72 72),Z7719,Z1395⟩,⟨(R (R Z2267 u12 12) u48 48),(R (R Z5544 u100 100) u106 106),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3124,(R Z6215 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),Z4186,Z7168,(R u76 (R u68 Z606 68) 76)⟩,⟨Z1553,(R Z4897 u72 72),Z7851,Z1553⟩,⟨(R u113 Z2526 113),Z5684,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6450 u92 92),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4436,(R Z7292 u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1899,Z5166,Z1899,Z1899⟩,⟨Z2768,Z5790,Z2768,Z2768⟩,⟨Z3531,Z6659,Z3531,Z3531⟩⟩,⟨⟨Z1238,Z4618,Z7619,Z1238⟩,⟨(R u40 Z2042 40),(R Z5384 u86 86),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2965,Z6043,Z2965,Z2965⟩,⟨Z3718,(R Z6959 u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z3980 u72 72),Z7102,(R u79 Z340 79)⟩,⟨Z1481,(R (R Z4828 u72 72) u100 100),Z7740,Z1481⟩,⟨(R Z2344 u111 111),Z5574,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3195,(R Z6258 u83 83),Z3195,Z3195⟩⟩,⟨⟨Z671,(R Z4282 u86 86),(R (R Z7215 u82 82) u92 92),Z671⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5087 u86 86),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2544 49),Z5719,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),Z6495,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z941 u20 20),Z4484,(R Z7361 u83 83),(R Z941 u20 20)⟩,⟨Z1930,(R (R Z5317 u86 86) u100 100),Z1930,Z1930⟩,⟨Z2800,Z5816,Z2800,Z2800⟩,⟨Z3582,(R Z6691 u116 116),Z3582,Z3582⟩⟩,⟨⟨Z1282,(R Z4668 u106 106),(R Z7646 u92 92),Z1282⟩,⟨Z2122,(R Z5410 u86 86),Z2122,Z2122⟩,⟨Z2992,Z6086,Z2992,Z2992⟩,⟨Z3745,Z6983,Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z6989 u116 116),(R u1 Z5 1)⟩,⟨Z1288,Z4684,(R Z7651 u92 92),Z1288⟩,⟨Z2138,Z5429,Z2138,Z2138⟩,⟨(R Z3012 u106 106),Z6095,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4002 u72 72),(R Z7107 u92 92),(R u40 Z368 40)⟩,⟨Z1496,(R (R Z4839 u72 72) u100 100),Z7746,Z1496⟩,⟨Z2354,Z5585,Z2354,Z2354⟩,⟨Z3200,(R Z6274 u83 83),Z3200,Z3200⟩⟩,⟨⟨Z690,(R Z4294 u86 86),(R (R Z7224 u82 82) u116 116),Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5102,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z5729,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3322,Z6515,Z3322,Z3322⟩⟩,⟨⟨Z1037,Z4502,(R Z7394 u83 83),Z1037⟩,⟨(R u40 Z1935 40),(R Z5329 u86 86),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2805 u86 86),(R Z5822 u106 106),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3594,(R Z6702 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,Z7014,(R u1 Z43 1)⟩,⟨Z1304,(R Z4754 u72 72),(R Z7676 u92 92),Z1304⟩,⟨Z2155,(R Z5481 u106 106),Z2155,Z2155⟩,⟨(R u127 Z3057 127),Z6139,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4040 u72 72),(R Z7125 u116 116),(R u65 Z450 65)⟩,⟨Z1513,(R (R (R Z4861 u72 72) u100 100) u106 106),Z7768,Z1513⟩,⟨Z2382,(R Z5611 u100 100),Z2382,Z2382⟩,⟨Z3224,Z6326,Z3224,Z3224⟩⟩,⟨⟨Z717,Z4338,(R (R Z7245 u82 82) u116 116),Z717⟩,⟨Z1765,Z5130,Z1765,Z1765⟩,⟨Z2664,(R Z5755 u100 100),Z2664,Z2664⟩,⟨Z3418,Z6551,Z3418,Z3418⟩⟩,⟨⟨Z1084,Z4544,Z7440,Z1084⟩,⟨Z1967,(R Z5350 u86 86),Z1967,Z1967⟩,⟨(R u127 Z2850 127),(R Z5852 u106 106),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3639,(R Z6902 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3854,(R Z7042 u82 82),(R u65 Z238 65)⟩,⟨Z1343,(R (R Z4791 u72 72) u86 86),(R Z7694 u116 116),Z1343⟩,⟨(R Z2236 u111 111),Z5529,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3094,(R Z6182 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z512,Z4158,Z7146,Z512⟩,⟨Z1536,(R (R Z4883 u72 72) u106 106),Z7833,Z1536⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R Z5656 u106 106),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,⟨(R u63 Z3247 63),Z6426,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4396 u106 106),(R Z7278 u82 82),(R u79 Z748 79)⟩,⟨(R u40 Z1829 40),(R Z5152 u100 100),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2731 113),(R Z5774 u100 100),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,Z6610,Z3496,Z3496⟩⟩,⟨⟨(R Z1154 u24 24),(R Z4586 u100 100),(R Z7573 u92 92),(R Z1154 u24 24)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5372 u86 86),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u49 Z2930 49),Z5935,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3692,Z6933,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3880,(R Z7070 u92 92),(R (R Z295 u66 66) u72 72)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z4815 u72 72),Z7726,(R (R Z1418 u12 12) u20 20)⟩,⟨Z2295,(R Z5550 u100 100),Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z6226 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4260 u86 86),(R (R Z7186 u82 82) u83 83),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5075 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z5706,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z6471 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z885 u20 20),Z4458,(R Z7305 u83 83),(R Z885 u20 20)⟩,⟨Z1918,(R Z5177 u106 106),Z1918,Z1918⟩,⟨Z2775,(R Z5797 u106 106),Z2775,Z2775⟩,⟨Z3543,Z6670,Z3543,Z3543⟩⟩,⟨⟨Z1256,Z4632,(R Z7631 u116 116),Z1256⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z5394 u86 86),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z2977,Z6059,Z2977,Z2977⟩,⟨Z3726,(R Z6971 u92 92),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3771,Z6993,(R u1 Z11 1)⟩,⟨Z1292,Z4700,(R (R Z7657 u92 92) u116 116),Z1292⟩,⟨Z2142,(R Z5444 u100 100),Z2142,Z2142⟩,⟨(R Z3016 u106 106),(R Z6103 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4012 u72 72) u100 100),(R Z7112 u92 92),(R u1 Z414 1)⟩,⟨Z1501,(R Z4848 u72 72),(R Z7756 u116 116),Z1501⟩,⟨Z2358,(R Z5591 u106 106),Z2358,Z2358⟩,⟨Z3208,(R Z6286 u83 83),Z3208,Z3208⟩⟩,⟨⟨Z694,(R Z4306 u86 86),(R (R Z7228 u82 82) u92 92),Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5106,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),(R Z5736 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3328,(R Z6523 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z1048,(R Z4514 u100 100),Z7412,Z1048⟩,⟨(R u40 Z1939 40),(R (R Z5333 u86 86) u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u63 Z2814 63),Z5827,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,Z6710,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,Z7026,(R u1 Z104 1)⟩,⟨Z1308,(R (R Z4761 u72 72) u106 106),(R Z7680 u92 92),Z1308⟩,⟨Z2189,(R Z5493 u106 106),Z2189,Z2189⟩,⟨Z3068,Z6151,Z3068,Z3068⟩⟩,⟨⟨Z477,(R Z4048 u72 72),Z7129,Z477⟩,⟨Z1517,(R (R Z4866 u72 72) u100 100),Z7783,Z1517⟩,⟨(R u112 Z2389 112),(R Z5616 u100 100),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3228,Z6334,Z3228,Z3228⟩⟩,⟨⟨(R Z721 u80 80),Z4348,(R Z7251 u82 82),(R Z721 u80 80)⟩,⟨Z1791,(R Z5138 u100 100),Z1791,Z1791⟩,⟨(R Z2671 u20 20),(R Z5760 u100 100),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3455,Z6562,Z3455,Z3455⟩⟩,⟨⟨Z1094,Z4552,Z7444,Z1094⟩,⟨(R Z1971 u104 104),(R (R Z5356 u86 86) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u40 Z2865 40),Z5861,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3645,(R Z6907 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z250,Z3861,(R Z7048 u82 82),Z250⟩,⟨Z1356,(R (R Z4796 u72 72) u86 86),(R Z7702 u116 116),Z1356⟩,⟨(R Z2241 u111 111),Z5534,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3100,(R Z6195 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4168,(R Z7160 u116 116),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1545,(R (R Z4888 u72 72) u106 106),Z7839,Z1545⟩,⟨(R u49 Z2514 49),(R Z5664 u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R Z6438 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4418,(R (R Z7284 u82 82) u116 116),(R u79 Z754 79)⟩,⟨Z1871,(R Z5158 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R Z5780 u100 100),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3506,(R Z6619 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z1181 u83 83),(R Z4594 u106 106),Z7584,(R Z1181 u83 83)⟩,⟨(R Z2029 u111 111),(R (R Z5376 u86 86) u100 100),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2946 113),Z6030,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3699,Z6937,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z300,Z3885,Z7078,Z300⟩,⟨Z1464,(R (R Z4819 u72 72) u106 106),(R Z7730 u116 116),Z1464⟩,⟨Z2326,Z5558,Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R Z6234 u83 83),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4267 u86 86),(R Z7192 u82 82),(R u79 Z648 79)⟩,⟨Z1606,(R Z5079 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2536 113),(R Z5711 u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R (R Z6482 u92 92) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z889,Z4470,(R (R Z7333 u83 83) u92 92),Z889⟩,⟨Z1923,Z5190,Z1923,Z1923⟩,⟨Z2779,Z5802,Z2779,Z2779⟩,⟨Z3559,(R Z6678 u116 116),Z3559,Z3559⟩⟩,⟨⟨Z1262,Z4648,(R Z7638 u92 92),Z1262⟩,⟨Z2087,(R (R Z5398 u86 86) u106 106),Z2087,Z2087⟩,⟨Z2984,Z6067,Z2984,Z2984⟩,⟨Z3732,(R Z6976 u92 92),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,Z6999,(R u65 Z29 65)⟩,⟨Z1296,Z4708,(R Z7662 u92 92),Z1296⟩,⟨Z2146,(R Z5457 u106 106),Z2146,Z2146⟩,⟨(R u63 Z3024 63),Z6118,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4020 u72 72),(R Z7116 u92 92),(R u1 Z426 1)⟩,⟨Z1505,(R (R Z4852 u72 72) u106 106),(R Z7760 u116 116),Z1505⟩,⟨Z2368,(R Z5598 u100 100),Z2368,Z2368⟩,⟨Z3213,Z6299,Z3213,Z3213⟩⟩,⟨⟨Z702,Z4314,(R (R (R Z7235 u82 82) u92 92) u116 116),Z702⟩,⟨Z1730,(R Z5117 u100 100),Z1730,Z1730⟩,⟨(R u49 Z2597 49),Z5741,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,Z6531,Z3378,Z3378⟩⟩,⟨⟨(R Z1070 u86 86),Z4522,(R Z7424 u92 92),(R Z1070 u86 86)⟩,⟨Z1943,(R Z5339 u86 86),Z1943,Z1943⟩,⟨(R u63 Z2826 63),(R Z5838 u106 106),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3617,(R Z6889 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3830,(R Z7031 u116 116),(R u1 Z213 1)⟩,⟨Z1324,(R Z4766 u72 72),(R Z7684 u92 92),Z1324⟩,⟨Z2214,Z5509,Z2214,Z2214⟩,⟨Z3080,(R Z6159 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R Z483 u12 12),Z4138,(R Z7134 u116 116),(R Z483 u12 12)⟩,⟨Z1521,(R Z4873 u72 72),Z7793,Z1521⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5629,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z6343,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4364,(R Z7255 u82 82),(R u15 Z731 15)⟩,⟨(R (R Z1814 u67 67) u100 100),Z5142,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u49 Z2701 49),(R Z5765 u100 100),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3462,Z6571,Z3462,Z3462⟩⟩,⟨⟨(R Z1098 u24 24),(R Z4560 u100 100),(R Z7458 u116 116),(R Z1098 u24 24)⟩,⟨Z1975,(R Z5362 u86 86),Z1975,Z1975⟩,⟨(R Z2881 u24 24),Z5868,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3663,(R (R Z6914 u82 82) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z263,Z3868,(R Z7052 u82 82),Z263⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z4803 u72 72) u100 100),(R Z7709 u116 116),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2250,Z5541,Z2250,Z2250⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6210 u82 82),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4180,Z7165,(R u76 (R u68 Z593 68) 76)⟩,⟨(R Z1550 u86 86),(R Z4893 u72 72),Z7845,(R Z1550 u86 86)⟩,⟨(R u49 Z2522 49),(R Z5670 u100 100),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3257 127),Z6445,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4426,(R Z7289 u82 82),(R u15 Z766 15)⟩,⟨Z1894,Z5163,Z1894,Z1894⟩,⟨Z2750,(R Z5787 u100 100),Z2750,Z2750⟩,⟨Z3524,Z6627,Z3524,Z3524⟩⟩,⟨⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),Z4610,Z7596,(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨(R u40 Z2036 40),(R (R Z5381 u86 86) u100 100),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2955 113),(R Z6038 u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3706,(R Z6943 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u15 Z314 15),Z3915,Z7097,(R u15 Z314 15)⟩,⟨Z1471,(R Z4824 u72 72),Z7736,Z1471⟩,⟨Z2330,(R Z5569 u106 106),Z2330,Z2330⟩,⟨Z3177,(R Z6250 u83 83),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4276 u86 86) u100 100),(R (R Z7199 u82 82) u116 116),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),(R Z5083 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2541,(R Z5716 u100 100),Z2541,Z2541⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6490 u92 92),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z937,Z4478,(R Z7351 u83 83),Z937⟩,⟨(R u40 Z1927 40),(R Z5314 u86 86),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2791,Z5810,Z2791,Z2791⟩,⟨Z3572,Z6686,Z3572,Z3572⟩⟩,⟨⟨Z1271,(R Z4661 u106 106),(R Z7642 u92 92),Z1271⟩,⟨Z2108,(R Z5405 u86 86),Z2108,Z2108⟩,⟨Z2989,Z6079,Z2989,Z2989⟩,⟨Z3739,(R Z6980 u92 92),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3800,Z7008,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1300,Z4728,(R Z7666 u92 92),Z1300⟩,⟨Z2151,(R Z5470 u100 100),Z2151,Z2151⟩,⟨(R u127 Z3049 127),Z6131,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4028 u72 72),Z7120,(R u65 Z441 65)⟩,⟨Z1509,(R Z4857 u72 72),Z7764,Z1509⟩,⟨(R Z2374 u48 48),Z5606,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3220,Z6310,Z3220,Z3220⟩⟩,⟨⟨Z706,Z4328,(R Z7239 u82 82),Z706⟩,⟨Z1737,Z5125,Z1737,Z1737⟩,⟨(R u113 Z2632 113),Z5751,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,Z6539,Z3395,Z3395⟩⟩,⟨⟨Z1075,Z4532,(R Z7433 u92 92),Z1075⟩,⟨Z1957,(R Z5343 u86 86),Z1957,Z1957⟩,⟨(R u127 Z2841 127),(R Z5845 u106 106),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3632,Z6896,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3845,Z7036,(R u65 Z227 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z4787 u72 72) u86 86),Z7688,(R (R Z1338 u82 82) u92 92)⟩,⟨Z2223,Z5518,Z2223,Z2223⟩,⟨Z3089,Z6167,Z3089,Z3089⟩⟩,⟨⟨(R u76 Z488 76),Z4148,Z7140,(R u76 Z488 76)⟩,⟨Z1529,(R Z4877 u72 72),Z7807,Z1529⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z5642,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u63 Z3239 63),Z6410,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4374,(R (R Z7262 u82 82) u116 116),(R u15 Z738 15)⟩,⟨Z1821,(R Z5148 u100 100),Z1821,Z1821⟩,⟨(R u49 Z2713 49),(R (R Z5769 u100 100) u106 106),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3489,(R Z6591 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z1141,(R Z4570 u100 100),(R Z7486 u116 116),Z1141⟩,⟨(R u40 Z1980 40),(R (R Z5366 u86 86) u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2912,(R Z5907 u92 92),Z2912,Z2912⟩,⟨Z3670,(R Z6921 u83 83),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z270,Z3876,(R Z7062 u83 83),Z270⟩,⟨Z1398,(R Z4808 u72 72),(R Z7720 u116 116),Z1398⟩,⟨(R u112 Z2274 112),(R Z5545 u100 100),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3127 63),(R Z6218 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z4188,Z7169,(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4901 u72 72),(R Z7852 u116 116),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R Z5688 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R Z6454 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4440,(R Z7294 u83 83),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1901,Z5169,Z1901,Z1901⟩,⟨Z2769,Z5793,Z2769,Z2769⟩,⟨Z3536,(R Z6662 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z1241,Z4620,Z7622,Z1241⟩,⟨(R u40 Z2043 40),(R Z5385 u86 86),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2966,Z6050,Z2966,Z2966⟩,⟨Z3719,Z6960,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z3986 u72 72) u86 86),Z7103,(R u79 Z341 79)⟩,⟨Z1482,(R (R Z4831 u72 72) u106 106),Z7742,Z1482⟩,⟨(R Z2345 u111 111),Z5578,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3196,(R Z6259 u83 83),Z3196,Z3196⟩⟩,⟨⟨Z682,(R (R Z4286 u86 86) u106 106),(R Z7216 u82 82),Z682⟩,⟨Z1659,(R Z5092 u100 100),Z1659,Z1659⟩,⟨(R u49 Z2545 49),Z5722,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6503,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z1023,(R Z4486 u106 106),(R (R Z7367 u83 83) u116 116),Z1023⟩,⟨Z1931,(R (R Z5320 u86 86) u106 106),Z1931,Z1931⟩,⟨(R Z2801 u86 86),(R Z5817 u106 106),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3585,Z6694,Z3585,Z3585⟩⟩,⟨⟨Z1283,(R Z4670 u106 106),(R Z7647 u92 92),Z1283⟩,⟨(R Z2130 u106 106),(R Z5415 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2998,Z6087,Z2998,Z2998⟩,⟨Z3746,Z6984,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,Z6990,(R u1 Z6 1)⟩,⟨Z1289,Z4688,(R Z7654 u92 92),Z1289⟩,⟨Z2139,Z5430,Z2139,Z2139⟩,⟨Z3013,Z6098,Z3013,Z3013⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4006 u72 72),(R Z7108 u92 92),(R (R Z374 u4 4) u24 24)⟩,⟨Z1497,(R Z4841 u72 72),Z7747,Z1497⟩,⟨Z2355,Z5586,Z2355,Z2355⟩,⟨Z3201,(R Z6275 u83 83),Z3201,Z3201⟩⟩,⟨⟨Z691,(R Z4296 u86 86),(R Z7225 u82 82),Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5103,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R Z5732 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z6518,Z3324,Z3324⟩⟩,⟨⟨Z1038,Z4506,(R (R Z7395 u83 83) u116 116),Z1038⟩,⟨(R u40 Z1936 40),(R (R Z5330 u86 86) u100 100),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2806,Z5823,Z2806,Z2806⟩,⟨Z3595,(R Z6703 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,Z7015,(R u1 Z44 1)⟩,⟨Z1305,(R Z4757 u72 72),(R Z7677 u92 92),Z1305⟩,⟨Z2156,Z5485,Z2156,Z2156⟩,⟨(R u127 Z3061 127),Z6146,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4042 u72 72),Z7126,(R u65 Z452 65)⟩,⟨Z1514,(R (R Z4862 u72 72) u100 100),Z7770,Z1514⟩,⟨Z2383,(R Z5612 u100 100),Z2383,Z2383⟩,⟨Z3225,Z6327,Z3225,Z3225⟩⟩,⟨⟨(R Z718 u80 80),(R Z4341 u106 106),(R Z7246 u82 82),(R Z718 u80 80)⟩,⟨Z1770,Z5132,Z1770,Z1770⟩,⟨Z2668,(R Z5756 u100 100),Z2668,Z2668⟩,⟨Z3420,Z6555,Z3420,Z3420⟩⟩,⟨⟨Z1085,Z4546,(R Z7441 u116 116),Z1085⟩,⟨Z1968,(R Z5352 u86 86),Z1968,Z1968⟩,⟨(R u127 Z2852 127),Z5854,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3641,(R Z6904 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3858,(R Z7043 u82 82),(R u65 Z239 65)⟩,⟨Z1344,(R (R (R Z4792 u72 72) u86 86) u106 106),Z7695,Z1344⟩,⟨(R Z2237 u111 111),Z5530,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3095,(R (R Z6186 u82 82) u92 92),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z530 15),Z4160,Z7151,(R u15 Z530 15)⟩,⟨Z1538,(R (R Z4884 u72 72) u106 106),Z7835,Z1538⟩,⟨(R u49 Z2509 49),Z5660,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),Z6430,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4402,(R Z7279 u82 82),(R u79 Z749 79)⟩,⟨(R u40 Z1830 40),(R Z5154 u100 100),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2732 113),(R Z5776 u100 100),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,Z6611,Z3498,Z3498⟩⟩,⟨⟨(R u88 Z1158 88),(R Z4588 u100 100),(R (R Z7575 u92 92) u116 116),(R u88 Z1158 88)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5373 u86 86) u100 100),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u49 Z2932 49),(R Z5943 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3694,(R Z6934 u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),Z3881,Z7071,(R (R (R Z296 u66 66) u72 72) u86 86)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z4816 u72 72) u100 100),(R Z7727 u116 116),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2300,(R Z5552 u106 106),Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z6227 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4262 u86 86),(R Z7189 u82 82),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5076 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),(R Z5708 u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z6474 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z886 u20 20),Z4462,(R (R Z7320 u83 83) u92 92),(R Z886 u20 20)⟩,⟨Z1919,Z5178,Z1919,Z1919⟩,⟨Z2776,(R Z5799 u106 106),Z2776,Z2776⟩,⟨Z3553,Z6671,Z3553,Z3553⟩⟩,⟨⟨Z1257,Z4638,Z7632,Z1257⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z5395 u86 86),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨Z2978,Z6062,Z2978,Z2978⟩,⟨Z3727,(R Z6972 u92 92),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3773,Z6995,(R u1 Z12 1)⟩,⟨Z1293,Z4702,(R Z7658 u92 92),Z1293⟩,⟨Z2143,(R Z5447 u106 106),Z2143,Z2143⟩,⟨(R Z3017 u106 106),(R Z6106 u83 83),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4014 u72 72),(R Z7113 u92 92),(R u1 Z415 1)⟩,⟨Z1502,(R (R Z4849 u72 72) u100 100),Z7757,Z1502⟩,⟨Z2365,Z5595,Z2365,Z2365⟩,⟨Z3209,(R Z6287 u83 83),Z3209,Z3209⟩⟩,⟨⟨Z695,(R Z4308 u86 86),(R (R Z7229 u82 82) u92 92),Z695⟩,⟨Z1712,Z5112,Z1712,Z1712⟩,⟨(R u113 Z2575 113),(R Z5737 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,Z6526,Z3372,Z3372⟩⟩,⟨⟨Z1049,(R Z4516 u100 100),Z7421,Z1049⟩,⟨(R u40 Z1940 40),(R Z5334 u86 86),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2815 63),Z5829,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,Z6711,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z194,Z3827,(R Z7028 u116 116),Z194⟩,⟨Z1311,(R Z4762 u72 72),(R Z7681 u92 92),Z1311⟩,⟨Z2205,Z5500,Z2205,Z2205⟩,⟨Z3071,Z6154,Z3071,Z3071⟩⟩,⟨⟨Z478,(R Z4126 u86 86),Z7131,Z478⟩,⟨Z1518,(R (R Z4867 u72 72) u100 100),Z7786,Z1518⟩,⟨(R u112 Z2390 112),(R Z5618 u106 106),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3229,Z6335,Z3229,Z3229⟩⟩,⟨⟨(R Z723 u80 80),Z4350,(R Z7252 u82 82),(R Z723 u80 80)⟩,⟨Z1808,Z5139,Z1808,Z1808⟩,⟨(R Z2672 u20 20),(R (R Z5761 u100 100) u106 106),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3456,Z6563,Z3456,Z3456⟩⟩,⟨⟨Z1095,(R Z4554 u100 100),Z7449,Z1095⟩,⟨(R Z1972 u104 104),(R Z5357 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2870,Z5862,Z2870,Z2870⟩,⟨Z3647,(R Z6908 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z258,Z3863,(R Z7049 u82 82),Z258⟩,⟨Z1361,(R (R Z4797 u72 72) u86 86),Z7703,Z1361⟩,⟨Z2242,(R Z5535 u106 106),Z2242,Z2242⟩,⟨Z3109,(R Z6199 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4170,Z7161,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1547 u86 86),(R Z4889 u72 72),(R Z7840 u116 116),(R Z1547 u86 86)⟩,⟨(R u49 Z2515 49),(R (R Z5665 u100 100) u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R Z6439 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z4419,(R Z7285 u82 82),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1873,Z5159,Z1873,Z1873⟩,⟨(R u113 Z2743 113),(R Z5781 u100 100),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,Z6622,Z3517,Z3517⟩⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R Z4596 u106 106),(R Z7585 u116 116),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z2031 40),(R (R Z5377 u86 86) u100 100),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u113 Z2947 113),Z6031,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3701,Z6938,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u15 Z305 15),Z3886,Z7080,(R u15 Z305 15)⟩,⟨Z1465,(R Z4820 u72 72),(R Z7731 u116 116),Z1465⟩,⟨Z2327,Z5563,Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R Z6235 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4270 u86 86),(R Z7193 u82 82),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),(R Z5080 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2537 113),(R Z5712 u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z6483 u92 92) u116 116),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z934,Z4472,(R (R Z7338 u83 83) u92 92),Z934⟩,⟨Z1924,Z5191,Z1924,Z1924⟩,⟨Z2781,Z5804,Z2781,Z2781⟩,⟨Z3560,(R Z6679 u116 116),Z3560,Z3560⟩⟩,⟨⟨Z1264,(R Z4652 u106 106),(R Z7639 u92 92),Z1264⟩,⟨Z2104,(R (R Z5400 u86 86) u106 106),Z2104,Z2104⟩,⟨Z2986,Z6070,Z2986,Z2986⟩,⟨Z3733,(R Z6977 u92 92),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3795,Z7000,(R u65 Z30 65)⟩,⟨Z1297,Z4722,(R Z7663 u92 92),Z1297⟩,⟨Z2147,(R Z5464 u100 100),Z2147,Z2147⟩,⟨(R u63 Z3025 63),(R Z6122 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4022 u72 72) u106 106),(R Z7117 u92 92),(R u65 Z434 65)⟩,⟨Z1506,(R Z4853 u72 72),Z7761,Z1506⟩,⟨(R Z2369 u48 48),Z5599,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3214,(R Z6302 u92 92),Z3214,Z3214⟩⟩,⟨⟨Z703,Z4318,(R (R Z7236 u82 82) u92 92),Z703⟩,⟨Z1733,Z5118,Z1733,Z1733⟩,⟨(R u49 Z2598 49),Z5742,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,Z6534,Z3380,Z3380⟩⟩,⟨⟨(R Z1071 u86 86),Z4524,(R Z7429 u92 92),(R Z1071 u86 86)⟩,⟨Z1944,(R Z5340 u86 86),Z1944,Z1944⟩,⟨(R u127 Z2834 127),(R Z5840 u106 106),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3618,Z6890,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3831,Z7033,(R u65 Z221 65)⟩,⟨Z1333,(R Z4767 u72 72),(R (R Z7685 u92 92) u116 116),Z1333⟩,⟨Z2217,Z5510,Z2217,Z2217⟩,⟨Z3085,Z6162,Z3085,Z3085⟩⟩,⟨⟨Z484,Z4140,Z7135,Z484⟩,⟨Z1522,(R Z4874 u72 72),(R Z7795 u116 116),Z1522⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5636 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),Z6346,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4366,(R Z7256 u82 82),(R u15 Z732 15)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5145,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u49 Z2705 49),(R Z5766 u100 100),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3465,Z6579,Z3465,Z3465⟩⟩,⟨⟨(R Z1100 u24 24),(R (R Z4562 u100 100) u106 106),Z7459,(R Z1100 u24 24)⟩,⟨(R Z1976 u104 104),(R (R Z5363 u86 86) u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u88 Z2889 88),Z5872,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3665,(R Z6915 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z264,Z3873,(R (R Z7056 u83 83) u92 92),Z264⟩,⟨(R Z1390 u92 92),(R Z4805 u72 72),Z7710,(R Z1390 u92 92)⟩,⟨Z2256,(R Z5542 u100 100),Z2256,Z2256⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6211 u82 82),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u76 Z595 76),Z4182,Z7166,(R u76 Z595 76)⟩,⟨(R Z1551 u86 86),(R Z4895 u72 72),(R Z7846 u116 116),(R Z1551 u86 86)⟩,⟨(R u49 Z2524 49),(R Z5671 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z6446,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z811,Z4428,(R (R Z7290 u82 82) u116 116),Z811⟩,⟨Z1896,Z5164,Z1896,Z1896⟩,⟨Z2753,(R Z5788 u100 100),Z2753,Z2753⟩,⟨Z3527,Z6654,Z3527,Z3527⟩⟩,⟨⟨Z1235,Z4612,Z7604,Z1235⟩,⟨(R u40 Z2037 40),(R Z5382 u86 86),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2956 113),(R Z6039 u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3710,Z6944,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z3946 u106 106),Z7098,(R u15 Z317 15)⟩,⟨Z1478,(R Z4825 u72 72),Z7737,Z1478⟩,⟨(R Z2342 u111 111),(R Z5570 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3190,(R Z6254 u83 83),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z660 79),(R Z4278 u86 86),(R Z7200 u82 82),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R Z5085 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2542 49),Z5717,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R Z6491 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z939 u20 20),Z4480,(R Z7352 u83 83),(R Z939 u20 20)⟩,⟨(R u40 Z1928 40),(R Z5315 u86 86),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2793,Z5814,Z2793,Z2793⟩,⟨Z3575,Z6687,Z3575,Z3575⟩⟩,⟨⟨Z1273,(R Z4662 u106 106),(R Z7643 u92 92),Z1273⟩,⟨Z2109,(R Z5406 u86 86),Z2109,Z2109⟩,⟨Z2990,Z6082,Z2990,Z2990⟩,⟨Z3741,(R Z6981 u92 92),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3810,Z7010,(R u1 Z40 1)⟩,⟨Z1301,Z4732,(R Z7673 u92 92),Z1301⟩,⟨Z2152,(R Z5471 u100 100),Z2152,Z2152⟩,⟨(R u127 Z3050 127),Z6134,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4030 u72 72),Z7122,(R u65 Z446 65)⟩,⟨Z1510,(R Z4858 u72 72),Z7765,Z1510⟩,⟨(R u112 Z2376 112),(R Z5608 u100 100),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3221,Z6311,Z3221,Z3221⟩⟩,⟨⟨Z714,(R Z4330 u100 100),(R Z7240 u82 82),Z714⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),Z5127,(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨(R u113 Z2634 113),Z5752,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,Z6546,Z3397,Z3397⟩⟩,⟨⟨Z1081,Z4534,Z7434,Z1081⟩,⟨Z1958,(R Z5344 u86 86),Z1958,Z1958⟩,⟨(R u127 Z2846 127),(R Z5846 u106 106),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3633,(R Z6898 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3847,(R Z7038 u82 82),(R u65 Z232 65)⟩,⟨(R Z1339 u82 82),(R (R Z4788 u72 72) u86 86),Z7689,(R Z1339 u82 82)⟩,⟨Z2224,Z5520,Z2224,Z2224⟩,⟨Z3091,(R (R Z6170 u82 82) u83 83),Z3091,Z3091⟩⟩,⟨⟨Z491,(R Z4152 u100 100),(R Z7142 u116 116),Z491⟩,⟨Z1530,(R Z4880 u72 72),Z7811,Z1530⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),Z5650,(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,⟨(R u63 Z3241 63),Z6411,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4378,(R Z7263 u82 82),(R u15 Z739 15)⟩,⟨(R u40 Z1823 40),(R Z5149 u100 100),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2718 49),(R (R Z5771 u100 100) u106 106),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3491,Z6595,Z3491,Z3491⟩⟩,⟨⟨Z1142,(R Z4572 u100 100),Z7488,Z1142⟩,⟨Z2015,(R Z5367 u86 86),Z2015,Z2015⟩,⟨(R u49 Z2920 49),Z5915,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3689,(R Z6922 u83 83),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z272,Z3877,(R (R Z7065 u83 83) u116 116),Z272⟩,⟨Z1401,(R Z4810 u72 72),Z7722,Z1401⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z5546 u100 100),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨(R u63 Z3128 63),(R Z6219 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,(R Z4254 u86 86),(R Z7171 u116 116),Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4902 u72 72),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),(R Z5691 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R Z6455 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4444 u106 106),(R (R Z7295 u83 83) u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1906,(R Z5173 u106 106),Z1906,Z1906⟩,⟨Z2771,Z5794,Z2771,Z2771⟩,⟨Z3538,(R Z6663 u116 116),Z3538,Z3538⟩⟩,⟨⟨Z1242,(R Z4624 u106 106),Z7625,Z1242⟩,⟨(R u40 Z2046 40),(R Z5387 u86 86),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2968,Z6051,Z2968,Z2968⟩,⟨Z3722,Z6966,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z3990 u72 72),(R Z7104 u116 116),(R u79 Z346 79)⟩,⟨Z1490,(R Z4832 u72 72),Z7743,Z1490⟩,⟨(R Z2347 u111 111),Z5579,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3197,(R Z6262 u83 83),Z3197,Z3197⟩⟩,⟨⟨Z685,(R (R Z4288 u86 86) u106 106),(R Z7217 u82 82),Z685⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5093,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z5724,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,Z6510,Z3317,Z3317⟩⟩,⟨⟨Z1025,(R Z4488 u106 106),(R Z7369 u83 83),Z1025⟩,⟨Z1932,(R Z5325 u86 86),Z1932,Z1932⟩,⟨(R Z2802 u86 86),(R Z5818 u106 106),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3587,Z6695,Z3587,Z3587⟩⟩,⟨⟨Z1285,(R Z4672 u106 106),(R Z7648 u92 92),Z1285⟩,⟨(R Z2131 u106 106),(R Z5416 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3002,(R Z6090 u116 116),Z3002,Z3002⟩,⟨Z3747,Z6986,Z3747,Z3747⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35339 ok35339)
