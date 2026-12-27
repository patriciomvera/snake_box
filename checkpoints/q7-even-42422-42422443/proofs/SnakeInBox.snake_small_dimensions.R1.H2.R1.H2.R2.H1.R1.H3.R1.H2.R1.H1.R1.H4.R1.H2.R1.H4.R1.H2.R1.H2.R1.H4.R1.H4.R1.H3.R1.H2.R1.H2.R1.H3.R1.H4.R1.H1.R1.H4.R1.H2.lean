import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s29525 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 6778429477) (lf 783712100559470620) (lf 6778429477) (lf 6778429477)) (node (lf 61028197556295) (lf 122606687289382) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880279) (lf 846766895805202468) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033271307) (lf 89620667072540) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 95663954706478) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675162) (lf 1099000916973879352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852565098911132447113276) (lf 134151828045866) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161436819) (lf 864791194952532022) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 100063075106870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443580645) (lf 9002857859474782650376) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 134155183489116) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 119859854442586) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 1004406080123928584) (lf 1564859) (lf 1564859)) (node (lf 7584211047) (lf 120956211920916) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 111056580591684) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 7084369465202851627036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16309248211) (lf 12819251250) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950943288) (lf 1044925280483475492) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1206973497100812292) (lf 107212853608476) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 92487031319406406267060242) (lf 100062001020980) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16980353181) (lf 122610311200836) (lf 16980353181) (lf 16980353181)) (node (lf 9445872510601273245884) (lf 11945934898) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 5838921751) (lf 102265520767034) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 963875879145553984) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040911047) (lf 103363488743436) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 97862441009202) (lf 3293461) (lf 3293461))) (node (node (lf 8117414157133615939732) (lf 783712100156669968) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231119008) (lf 76971720040460) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986913395) (lf 9002857866071852417044) (lf 7986913395) (lf 7986913395)) (node (lf 3162439) (lf 9003074085033454960744) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 13086654499) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 8043744272225569259548) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 65426915254343) (lf 15570108479) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 129753513033766) (lf 2056315) (lf 2056315))) (node (node (lf 3154239499) (lf 95668451147822) (lf 3154239499) (lf 3154239499)) (node (lf 64324987412517) (lf 1116998268757737524) (lf 64324987412517) (lf 64324987412517)) (node (lf 876647) (lf 1062972121699680338) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 129754720993336) (lf 2056383) (lf 2056383))) (node (node (lf 12416360585) (lf 963877535526600768) (lf 12416360585) (lf 12416360585)) (node (lf 138001260109995) (lf 1135012667535917120) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449976939) (lf 891789696731480076) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 8707773031077955321912) (lf 3260709) (lf 3260709))) (node (node (lf 1826977) (lf 105557411659792) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 1004418175557320724) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846315699) (lf 8707610890496253411364) (lf 16846315699) (lf 16846315699)) (lf 3162451))) (node (node (node (lf 11208302727) (lf 10939383824) (lf 11208302727) (lf 11208302727)) (node (lf 12684927117) (lf 95665028235310) (lf 12684927117) (lf 12684927117)) (node (lf 189124053827673) (lf 1004411580500721714) (lf 189124053827673) (lf 189124053827673)) (node (lf 16846250171) (lf 9002857875967457067046) (lf 16846250171) (lf 16846250171))) (node (node (lf 1543675923) (lf 119857706909748) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 1135026961187029044) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925283) (lf 6936723444023752441864) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 129755660517446) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361555) (lf 1135014321366990912) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810909) (lf 1135026961187209306) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772246187) (lf 8560027921910960783380) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 909830484728037436) (lf 3522863) (lf 3522863))) (node (node (lf 6509830161) (lf 105558351282192) (lf 6509830161) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 1004413778584485924) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104933028069) (lf 127554355527716) (lf 139104933028069) (lf 139104933028069)) (lf 3514795)))) (node (node (node (node (lf 155655) (lf 3539313) (lf 155655) (lf 155655)) (node (lf 3691372583) (lf 9150368772665060474908) (lf 3691372583) (lf 3691372583)) (node (lf 12322920488879339913230) (lf 12819185706) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577650871) (lf 891802890871013412) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403029131) (lf 837759151358033948) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 9150548926545760272430) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057755) (lf 1004413780195098684) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067049149) (lf 828755795830571050) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1243022086335799314) (lf 981884785264377910) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 3825655861) (lf 9298276005921082507318) (lf 3825655861) (lf 3825655861)) (node (lf 16443547813) (lf 6051198665889813790732) (lf 16443547813) (lf 16443547813)) (node (lf 3293453) (lf 6936804531906789441586) (lf 3293453) (lf 3293453))) (node (node (lf 85835946946058649289785356) (lf 1135026965952036954) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806208975238779568160) (lf 1004418174752014344) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449927727) (lf 6789203541226405904404) (lf 7449927727) (lf 7449927727)) (node (lf 3408193) (lf 129749620555844) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046750245) (lf 837755299040804892) (lf 7046750245) (lf 7046750245)) (node (lf 14832787605) (lf 12819333180) (lf 14832787605) (lf 14832787605)) (node (lf 136905775554745) (lf 93469628776486) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537246859) (lf 95668450787374) (lf 10537246859) (lf 10537246859)) (node (lf 1089973376620322978) (lf 864793387331960884) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778327) (lf 1004413780866187334) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 120958225186866) (lf 1007727) (lf 1007727))) (node (node (lf 1499287) (lf 102265520914490) (lf 1499287) (lf 1499287)) (node (lf 94902964506261946789871642) (lf 1116998268757852224) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15503777959) (lf 120955675049996) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 1044932977064869938) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 981870486713761808) (lf 270363) (lf 270363)) (node (lf 614467) (lf 1099000914021089292) (lf 614467) (lf 614467)) (node (lf 7986896947) (lf 7453376399873705295892) (lf 7986896947) (lf 7986896947)) (lf 3162443))) (node (node (node (lf 11074117765) (lf 107212852920336) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 9150566931048665137180) (lf 11745452171) (lf 11745452171)) (node (lf 47834326425623) (lf 15838576703) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 801731999043043366) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301985295) (lf 1116999921649516590) (lf 5301985295) (lf 5301985295)) (node (lf 64325524332597) (lf 6443089972) (lf 64325524332597) (lf 64325524332597)) (node (lf 106994141370981130044981282) (lf 129749620555839) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 12617187388) (lf 1958111) (lf 1958111))) (node (node (lf 101165808402580) (lf 105564055797824) (lf 101165808402580) (lf 101165808402580)) (node (lf 9224227824150619963546) (lf 117654187327566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449960523) (lf 9002902897670079692812) (lf 7449960523) (lf 7449960523)) (node (lf 3375401) (lf 1062950674377670712) (lf 3375401) (lf 3375401))) (node (node (lf 1826971) (lf 7516618768) (lf 1826971) (lf 1826971)) (node (lf 15503909063) (lf 1098983322371915796) (lf 15503909063) (lf 15503909063)) (node (lf 68727329415221) (lf 7453250307880231714852) (lf 68727329415221) (lf 68727329415221)) (lf 3277145))) (node (node (node (lf 11208417415) (lf 119857706909712) (lf 11208417415) (lf 11208417415)) (node (lf 103365502861452) (lf 819750797209681966) (lf 103365502861452) (lf 103365502861452)) (node (lf 51133398212635) (lf 1004423675128807474) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732084845) (lf 1098969576328855590) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570224147) (lf 7516618787) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 136347495825460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876069) (lf 101164197019656) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 129755928952906) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 13087014990) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 1135043453861691488) (lf 12685107357) (lf 12685107357)) (node (lf 68727060930661) (lf 747678907909849108) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391797) (lf 990895278289256508) (lf 3391797) (lf 3391797))) (node (node (lf 1581217) (lf 105560632983568) (lf 1581217) (lf 1581217)) (node (lf 14698504331) (lf 1062972118612672548) (lf 14698504331) (lf 14698504331)) (node (lf 1135043461982863588) (lf 6936777502612443775012) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 1138821) (lf 1138821)) (node (lf 6912663591) (lf 864776894657495068) (lf 6912663591) (lf 6912663591)) (node (lf 63227757748243) (lf 1004411579963850794) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528440295513) (lf 1098968476817063972) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13624270987) (lf 89620667285532) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 1116988373153349678) (lf 1466419) (lf 1466419)) (node (lf 1567320846287716380) (lf 1062972120223285308) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224522429) (lf 93464394498090) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537312403) (lf 100066497790006) (lf 10537312403) (lf 10537312403)) (node (lf 4362543157) (lf 9150449853951027707962) (lf 4362543157) (lf 4362543157)) (node (lf 7047274535) (lf 7748299120674179547148) (lf 7047274535) (lf 7047274535)) (node (lf 3440913) (lf 828760193877082162) (lf 3440913) (lf 3440913))) (node (node (lf 103914386186389) (lf 138549404860512) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705568800) (lf 1099000913752653832) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131407344877742) (lf 801722103438393364) (lf 131407344877742) (lf 131407344877742)) (node (lf 3522881) (lf 1099008059235991620) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 3825508361) (lf 864776895597117468) (lf 3825508361) (lf 3825508361)) (node (lf 14765670548) (lf 14966898758) (lf 14765670548) (lf 14765670548)) (node (lf 136905641238713) (lf 101166210285606) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537246853) (lf 864786796906020910) (lf 10537246853) (lf 10537246853)) (node (lf 33538930286643) (lf 102262098051124) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555800609) (lf 1062972120894373958) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105595) (lf 103366441533496) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 1116999922454822970) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 9150548936441364922432) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7584161895) (lf 6789203536828359393292) (lf 7584161895) (lf 7584161895)) (node (lf 3522845) (lf 9002857885863061717048) (lf 3522845) (lf 3522845))) (node (node (lf 778267) (lf 1134992876326060048) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 12819005460) (lf 1728707) (lf 1728707)) (node (lf 111830139851395719213236274) (lf 1044916484390453268) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3293515))) (node (node (node (lf 2617319431) (lf 13086654480) (lf 2617319431) (lf 2617319431)) (node (lf 15771984011) (lf 1134992876326617116) (lf 15771984011) (lf 15771984011)) (node (lf 999917328870719638) (lf 16375513151) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 7453313359374526644262) (lf 8255135803) (lf 8255135803))) (node (node (lf 9346855575561) (lf 102265520603188) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661720085) (lf 981902372551442484) (lf 33538661720085) (lf 33538661720085)) (node (lf 1876163) (lf 1099000919389798492) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 134153036005436) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 105564055928896) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 138546787385422) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040960235) (lf 90169885884436) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 9003056044246666379320) (lf 3244331) (lf 3244331))) (node (node (lf 1564815) (lf 100062001020944) (lf 1564815) (lf 1564815)) (node (lf 1630345) (lf 11006369828) (lf 1630345) (lf 1630345)) (node (lf 13724936103172250681444) (lf 101166076067876) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3178845))) (node (node (node (lf 1140924423) (lf 10939662352) (lf 1140924423) (lf 1140924423)) (node (lf 1062952877562298508) (lf 837765195719196718) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 104576584825608357357961242) (lf 1099000916571226162) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 97867943788586) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10134659219) (lf 136347495333923) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 864791190456238134) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047258149) (lf 115457848393736) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 129756465823826) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 138549404860494) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472861) (lf 122607492390962) (lf 139101174472861) (lf 139101174472861)) (node (lf 1639378441399517284) (lf 765693306419363860) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424567) (lf 8707854098070271393852) (lf 3424567) (lf 3424567))) (node (node (lf 352291) (lf 1135024762163740688) (lf 352291) (lf 352291)) (node (lf 1663117) (lf 14966636582) (lf 1663117) (lf 1663117)) (node (lf 7986896983) (lf 8560090981101837107236) (lf 7986896983) (lf 7986896983)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 127005338427527) (lf 85768349843484) (lf 127005338427527) (lf 127005338427527)) (node (lf 12470512453668770955282) (lf 1004423674591936554) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528305946681) (lf 7748542328248197529636) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7453250302387237781643) (lf 981891931620196380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 9298276001523035996206) (lf 32439284424723) (lf 32439284424723)) (node (lf 16980353243) (lf 115454224400447) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 1062942977796276266) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286293) (lf 1135007172595253302) (lf 1286293) (lf 1286293)) (node (lf 12953526455) (lf 102262098362426) (lf 12953526455) (lf 12953526455)) (node (lf 16040927463) (lf 7748371178268217606156) (lf 16040927463) (lf 16040927463)) (node (lf 3391763) (lf 8560136024794692288562) (lf 3391763) (lf 3391763))) (node (node (lf 103914386137229) (lf 138551552344176) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118368) (lf 1004400582834143244) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1657395039200723052) (lf 7748461254658811691028) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3227973) (lf 990900775847395398) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 1333096278577676296) (lf 864776897878818844) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1761367) (lf 1564760) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 115459861659686) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1140973579) (lf 95662746656814) (lf 1140973579) (lf 1140973579)) (node (lf 33538661834789) (lf 963875879145439284) (lf 33538661834789) (lf 33538661834789)) (node (lf 12987084341976450662432) (lf 1004423676739420234) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105535) (lf 115461069619256) (lf 2105535) (lf 2105535))) (node (node (lf 12416376981) (lf 105564055650368) (lf 12416376981) (lf 12416376981)) (node (lf 103916399583387) (lf 9150566950839874437184) (lf 103916399583387) (lf 103916399583387)) (node (lf 16712016103) (lf 8707691942095406694412) (lf 16712016103) (lf 16712016103)) (node (lf 3490079) (lf 7453376419664914595896) (lf 3490079) (lf 3490079))) (node (node (lf 1319067) (lf 95665028186128) (lf 1319067) (lf 1319067)) (node (lf 1459221259480481796) (lf 860288693830090772) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443662515) (lf 6567788577942053109796) (lf 16443662515) (lf 16443662515)) (lf 3440975))) (node (node (node (lf 4765048839) (lf 105557411520528) (lf 4765048839) (lf 4765048839)) (node (lf 15906201765) (lf 864786790262145070) (lf 15906201765) (lf 15906201765)) (node (lf 66526963769431) (lf 1004403883919212594) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 8707691956389057855526) (lf 16980598971) (lf 16980598971))) (node (node (lf 1224996691971784716) (lf 107215269134388) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93089501971846011145191444) (lf 1135024762163740724) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1892547) (lf 81372987424776) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 14764703812) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 1116998271643877440) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 1117010363386036310) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943819) (lf 738671707312914452) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 103359999148092) (lf 3359023) (lf 3359023))) (node (node (lf 2214830097) (lf 963872580610506768) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 1004403882979688484) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250566708) (lf 111061680865316) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3408225))) (node (node (node (lf 1122437) (lf 138549404860432) (lf 1122437) (lf 1122437)) (node (lf 11142112669538808283150) (lf 864786792409727022) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120410684874907) (lf 1004418177973239864) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 11409227818) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013723795) (lf 138549404860468) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 100062001217590) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564549) (lf 129751499767816) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 15838576728) (lf 3293443) (lf 3293443))) (node (node (lf 33537051025421) (lf 117658683834454) (lf 33537051025421) (lf 33537051025421)) (node (lf 516155) (lf 1004393985495842824) (lf 516155) (lf 516155)) (node (lf 1941733) (lf 9932668948) (lf 1941733) (lf 1941733)) (node (lf 3359035) (lf 945864778902454340) (lf 3359035) (lf 3359035))) (node (node (lf 1400995) (lf 138546787385360) (lf 1400995) (lf 1400995)) (node (lf 1810573) (lf 122606687125542) (lf 1810573) (lf 1810573)) (node (lf 16712130803) (lf 828752497295687716) (lf 16712130803) (lf 16712130803)) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 10773348927598900822020) (lf 783712102304301084) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 43435743043599) (lf 1004423674323501094) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880247) (lf 8117414159328276348964) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885902347) (lf 107212853116956) (lf 2885902347) (lf 2885902347)) (node (lf 131403384971407) (lf 1116988373153202222) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029609626) (lf 122608163520572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 7305739408983605051434) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1220629) (lf 878307492667850806) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1116992771199860790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638241445) (lf 1062924286098440200) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 129757942218856) (lf 3326217) (lf 3326217))) (node (node (lf 51129237020685) (lf 119857707090010) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 122604673859592) (lf 1564855) (lf 1564855)) (node (lf 7584211023) (lf 127553281785876) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 115454627168324) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 819740901605031964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569875) (lf 14966734898) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950812216) (lf 8707908128071660404772) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1206980094371930122) (lf 1116999920441557020) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102816619585683) (lf 100063074762804) (lf 102816619585683) (lf 102816619585683)) (node (lf 1826911) (lf 129757338239044) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 111062620389426) (lf 1056891) (lf 1056891))) (node (node (lf 10256777044238822162438) (lf 107214866595898) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 981890277923471424) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 9395798028) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 1044932977064706098) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939724) (lf 85765396856848) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 122604942458892) (lf 1597507) (lf 1597507)) (node (lf 7852679251) (lf 891794094777991188) (lf 7852679251) (lf 7852679251)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 10939383875) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 963856089681149980) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106488855) (lf 15570821224) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615731) (lf 134151559610406) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301723147) (lf 107214061436974) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412501) (lf 1135012667535654964) (lf 64324987412501) (lf 64324987412501)) (node (lf 942183) (lf 1098993765584617535) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 134152767569976) (lf 2023663) (lf 2023663))) (node (node (lf 12416458889) (lf 981890282822516800) (lf 12416458889) (lf 12416458889)) (node (lf 7010609527555859234970) (lf 1116998268758130752) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8255283307) (lf 945832893065232396) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 8707809059874974351416) (lf 3309861) (lf 3309861))) (node (node (lf 1269911) (lf 117653515960336) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 122605479329812) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16309182643) (lf 9002758795676143108132) (lf 16309182643) (lf 16309182643)) (lf 3277139))) (node (node (node (lf 13355786375) (lf 13086867472) (lf 13355786375) (lf 13355786375)) (node (lf 15906349221) (lf 1116988373152989230) (lf 15906349221) (lf 15906349221)) (node (lf 1794139) (lf 1004413779524010034) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 1062940778772856870) (lf 16846119099) (lf 16846119099))) (node (node (lf 1812111379) (lf 119859854393396) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796951) (lf 7516979252) (lf 31339772796951) (lf 31339772796951)) (node (lf 1990851) (lf 9002758780282980319240) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 134153707094086) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 117660831105102) (lf 10537361547) (lf 10537361547)) (node (lf 12953559227) (lf 9298276025712291807322) (lf 12953559227) (lf 12953559227)) (node (lf 9224444023324234301610) (lf 9002749779680795328532) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 945859281747066940) (lf 3162419) (lf 3162419))) (node (node (lf 6510092321) (lf 963875879145439248) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 1004418176631062564) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980582645) (lf 129753378816036) (lf 16980582645) (lf 16980582645)) (lf 3539297)))) (node (node (node (node (lf 155659) (lf 3539315) (lf 155659) (lf 155659)) (node (lf 3154436103) (lf 9297942725255005323292) (lf 3154436103) (lf 3154436103)) (node (lf 1728595) (lf 14966669354) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 945846087204765732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476770955) (lf 878304192388087836) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 981880383795314734) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555816989) (lf 1004418178241675324) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719085) (lf 8707691958588081111082) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1243022085866012676) (lf 981891933365026870) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 66524279136309) (lf 864793388271534138) (lf 66524279136309) (lf 66524279136309)) (node (lf 1099008067021611172) (lf 81373255860236) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3326221) (lf 828760192534904882) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280084) (lf 10939662432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 122604674023432) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449731119) (lf 6936777493816350752788) (lf 7449731119) (lf 7449731119)) (node (lf 3440961) (lf 134148203937860) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 3825524745) (lf 837755300114546716) (lf 3825524745) (lf 3825524745)) (node (lf 16443400341) (lf 14966816828) (lf 16443400341) (lf 16443400341)) (node (lf 136905775456441) (lf 8560054953404329705510) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537246859) (lf 107214061076526) (lf 10537246859) (lf 10537246859)) (node (lf 1089971177395601554) (lf 102259816349748) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778319) (lf 1004418178912763974) (lf 778319) (lf 778319)) (node (lf 1007679) (lf 127555295051826) (lf 1007679) (lf 1007679))) (node (node (lf 1761431) (lf 107214866743354) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550665770) (lf 1135012667535769664) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440925) (lf 1098976173398622258) (lf 3440925) (lf 3440925))) (node (node (lf 270351) (lf 85768349646864) (lf 270351) (lf 270351)) (node (lf 680003) (lf 1004392886789505044) (lf 680003) (lf 680003)) (node (lf 8255332435) (lf 7748542319452104507412) (lf 8255332435) (lf 8255332435)) (lf 3195211))) (node (node (node (lf 11074183301) (lf 95668450738192) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 9298140883638609985564) (lf 15772016811) (lf 15772016811)) (node (lf 103367511432038939215151126) (lf 15839256684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255332443) (lf 9002812839971183280166) (lf 8255332443) (lf 8255332443))) (node (node (lf 11745222795) (lf 1135002774548742190) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 7516831796) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892581) (lf 129757338239064) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 120958896275516) (lf 1958079) (lf 1958079))) (node (node (lf 101165137297544) (lf 105559559266368) (lf 101165137297544) (lf 101165137297544)) (node (lf 9224227823600260169882) (lf 119853210615886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8255266891) (lf 9002956940865608237068) (lf 8255266891) (lf 8255266891)) (node (lf 3424553) (lf 1098979471933505592) (lf 3424553) (lf 3424553))) (node (node (lf 1237135) (lf 136347495333904) (lf 1237135) (lf 1237135)) (node (lf 14430036103) (lf 1099000914557960212) (lf 14430036103) (lf 14430036103)) (node (lf 68727597867109) (lf 7748398213060121411620) (lf 68727597867109) (lf 68727597867109)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 119859854393360) (lf 13356032135) (lf 13356032135)) (node (lf 129754989936804) (lf 9150404811357684154414) (lf 129754989936804) (lf 129754989936804)) (node (lf 67626072694859) (lf 1044940128856637490) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084797) (lf 8707854085975643488294) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5570256915) (lf 10939662388) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 138546787516468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315726437) (lf 103363220307976) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 134153975529546) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111123) (lf 10939662414) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 1135043453861691504) (lf 16980091067) (lf 16980091067)) (node (lf 13429788193594314408036) (lf 93468420816916) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 1044938474623008828) (lf 3424565) (lf 3424565))) (node (node (lf 1335331) (lf 1116998268757737488) (lf 1335331) (lf 1335331)) (node (lf 1053962173196812426) (lf 1099000915631702052) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023543) (lf 7305712384087305895972) (lf 2023543) (lf 2023543)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 85767141883932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12470512453668972421186) (lf 1004413778987139114) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926621122649) (lf 7453376408669798318116) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 11476885643) (lf 107212853329948) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 1135002771931267118) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810651) (lf 1099000917242314812) (lf 1810651) (lf 1810651)) (node (lf 139104664527069) (lf 9002902914162754109482) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1220755) (lf 107214598438966) (lf 1220755) (lf 1220755)) (node (lf 66524816023605) (lf 9298023806540972556346) (lf 66524816023605) (lf 66524816023605)) (node (lf 7449927751) (lf 90169349013516) (lf 7449927751) (lf 7449927751)) (node (lf 3457297) (lf 8707691962986127622194) (lf 3457297) (lf 3457297))) (node (node (lf 121508719730843) (lf 138551552344160) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557171361) (lf 1004384090159480844) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129856946281) (lf 8560090972305744085012) (lf 62129856946281) (lf 62129856946281)) (node (lf 3547567) (lf 909835982286176326) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 7046897701) (lf 7896071240443822080028) (lf 7046897701) (lf 7046897701)) (node (lf 16376283284) (lf 14966931530) (lf 16376283284) (lf 16376283284)) (node (lf 141303956185273) (lf 103365233573926) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1155205) (lf 878307492130979886) (lf 1155205) (lf 1155205)) (node (lf 31339638579237) (lf 1116994970222805044) (lf 31339638579237) (lf 31339638579237)) (node (lf 12987084341976450695256) (lf 1099000917913403462) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105591) (lf 12348588088) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 1135009371618508858) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 9298122889031309770816) (lf 103916399648939) (lf 103916399648939)) (node (lf 7584161893) (lf 8707664920497642422284) (lf 7584161893) (lf 7584161893)) (node (lf 3359007) (lf 891813885987291192) (lf 3359007) (lf 3359007))) (node (node (lf 188431) (lf 95661001654288) (lf 188431) (lf 188431)) (node (lf 178127595151426) (lf 14966489108) (lf 178127595151426) (lf 178127595151426)) (node (lf 16577896691) (lf 9003056024455457079316) (lf 16577896691) (lf 16577896691)) (lf 3342667))) (node (node (node (lf 4764803079) (lf 100066497314832) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 1116978477548830748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553951382) (lf 16376127604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 7748461264554416341030) (lf 16980599027) (lf 16980599027))) (node (node (lf 18143082815497) (lf 107214866432052) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325524299813) (lf 117654187327540) (lf 64325524299813) (lf 64325524299813)) (node (lf 1876131) (lf 1099008066416705644) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 13556596804) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946378259) (lf 105560633008192) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311931) (lf 136347495825486) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846266603) (lf 6567779561946705330196) (lf 16846266603) (lf 16846266603)) (node (lf 3260715) (lf 9003074058645175894072) (lf 3260715) (lf 3260715))) (node (node (lf 1826959) (lf 100063074762768) (lf 1826959) (lf 1826959)) (node (lf 15637995657) (lf 12819136548) (lf 15637995657) (lf 15637995657)) (node (lf 13724936103172250681396) (lf 103365099356196) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3293533))) (node (node (node (lf 1140924421) (lf 13087146000) (lf 1140924421) (lf 1140924421)) (node (lf 129754989887628) (lf 9150422825756193669166) (lf 129754989887628) (lf 129754989887628)) (node (lf 104576584825608357357895706) (lf 122607895085112) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 101166478721066) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10403094675) (lf 136350381572148) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 9150449851752004452406) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852630117) (lf 9127526408) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 134154512400466) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 138551552344142) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 122608163479612) (lf 16980091037) (lf 16980091037)) (node (lf 1639378441600868452) (lf 97866467393556) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3473719) (lf 9003056046445689634876) (lf 3473719) (lf 3473719))) (node (node (lf 417827) (lf 119853210615824) (lf 417827) (lf 417827)) (node (lf 15906611403) (lf 1004400584578973734) (lf 15906611403) (lf 15906611403)) (node (lf 7986896951) (lf 9002812838871671652388) (lf 7986896951) (lf 7986896951)) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 85769423585308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698602707) (lf 1062972119015325738) (lf 14698602707) (lf 14698602707)) (node (lf 70926621024345) (lf 8707809048879858073636) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1155085) (lf 89620667432988) (lf 1155085) (lf 1155085)) (node (lf 63225878470707) (lf 837769590141796404) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832853149) (lf 122609640030276) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131196) (lf 1098971775352111146) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1220741) (lf 1135014320695902262) (lf 1220741) (lf 1220741)) (node (lf 136902151184567) (lf 1135009369001033786) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577798375) (lf 91268860657676) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 9002857882564526833714) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730837) (lf 1135043456478969976) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231151800) (lf 1004403881369075724) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1657395039200723048) (lf 828743701202665492) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3260741) (lf 1062958370959065158) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 1333122668064718884) (lf 9150449837458353291292) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 48934106587207) (lf 1826904) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531563521933496) (lf 11140792358) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1140973575) (lf 107214061289518) (lf 1140973575) (lf 1140973575)) (node (lf 33538661834773) (lf 981890277923356724) (lf 33538661834773) (lf 33538661834773)) (node (lf 843877) (lf 1099000918181838922) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 12348751928) (lf 2056439) (lf 2056439))) (node (node (lf 12416376969) (lf 105558351306816) (lf 12416376969) (lf 12416376969)) (node (lf 138001394393259) (lf 9298140903429819285568) (lf 138001394393259) (lf 138001394393259)) (node (lf 16712016101) (lf 7305757406889440149516) (lf 16712016101) (lf 16712016101)) (node (lf 3522847) (lf 9002902921859335503928) (lf 3522847) (lf 3522847))) (node (node (lf 1319063) (lf 1116988373152940048) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 1004406080929234964) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577880275) (lf 6789149506826970382372) (lf 16577880275) (lf 16577880275)) (lf 3457359))) (node (node (node (lf 79187223900077411688054791) (lf 105564055535632) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12684976269) (lf 95662746533934) (lf 12684976269) (lf 12684976269)) (node (lf 189122443157590) (lf 1004406082942500914) (lf 189122443157590) (lf 189122443157590)) (node (lf 16846315739) (lf 846767993974652966) (lf 16846315739) (lf 16846315739))) (node (node (lf 1224996691971784712) (lf 10939383860) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93091568025198314593337380) (lf 119853210615860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1892515) (lf 90169080578056) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 15570108484) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644179) (lf 1116998268757762112) (lf 3959644179) (lf 3959644179)) (node (lf 35738221977629) (lf 1135024762163953750) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040943787) (lf 7305649324896429572116) (lf 16040943787) (lf 16040943787)) (node (lf 3440943) (lf 7453376421863937851452) (lf 3440943) (lf 3440943))) (node (node (lf 4362346525) (lf 102261024309264) (lf 4362346525) (lf 4362346525)) (node (lf 58829979639883) (lf 1004406082002976804) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104933028083) (lf 115459727441956) (lf 139104933028083) (lf 139104933028083)) (lf 3440993))) (node (node (node (lf 1138699) (lf 138551552344080) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 9150449847353957941294) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003407855771) (lf 122607895248952) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419772) (lf 120957688315946) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161207443) (lf 138551552344116) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 963870382258569270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852564517) (lf 134149546344456) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 16375513176) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069837) (lf 1117010368419266646) (lf 51129237069837) (lf 51129237069837)) (node (lf 516151) (lf 12818907144) (lf 516151) (lf 516151)) (node (lf 2072813) (lf 108861583835156) (lf 2072813) (lf 2072813)) (node (lf 3391803) (lf 108857557303364) (lf 3391803) (lf 3391803))) (node (node (lf 1466531) (lf 136347495825424) (lf 1466531) (lf 1466531)) (node (lf 1941645) (lf 1004411579695415334) (lf 1941645) (lf 1941645)) (node (lf 16712130791) (lf 8707691955289546227748) (lf 16712130791) (lf 16712130791)) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 783712103512260636) (lf 125355399856260) (lf 125355399856260)) (node (lf 12322848423038629232654) (lf 1062972118746890278) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577781975) (lf 8560136017098110894116) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033517067) (lf 819744752848519196) (lf 5033517067) (lf 5033517067)) (node (lf 131403384938639) (lf 1135002771931119662) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956382669815962) (lf 891816085010505788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 7453313361573549899818) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 29139004465171) (lf 963870386754863158) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 1135007169977778230) (lf 1515577) (lf 1515577)) (node (lf 16443613413) (lf 990866690986934280) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 134155988795496) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569877) (lf 119859854573658) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 1004411577682149384) (lf 1564847) (lf 1564847)) (node (lf 7584210991) (lf 129752305074196) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 1098993765584617540) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 3825524773) (lf 9150404801462079504412) (lf 3825524773) (lf 3825524773)) (node (lf 8929206034056095482002) (lf 12819300408) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445145505848) (lf 9003056033251550101540) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1206980094170578948) (lf 1134996726765027356) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213631667) (lf 1116992771199516724) (lf 133603213631667) (lf 133603213631667)) (node (lf 794719) (lf 134153237332036) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 115460666966066) (lf 1056879) (lf 1056879))) (node (node (lf 1237139) (lf 963877535123947578) (lf 1237139) (lf 1237139)) (node (lf 33539064487979) (lf 105559559356480) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781959) (lf 115458116829196) (lf 16577781959) (lf 16577781959)) (node (lf 3326231) (lf 9002902918560800620594) (lf 3326231) (lf 3326231))) (node (node (lf 8117414155484147122316) (lf 864776894657298448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 1004423672578670604) (lf 565315) (lf 565315)) (node (lf 7852679219) (lf 945837291111743508) (lf 7852679219) (lf 7852679219)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 13087014947) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 981870487116922908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 65426915254295) (lf 15570108511) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389615723) (lf 6789203551122010554406) (lf 8389615723) (lf 8389615723))) (node (node (lf 3154239495) (lf 95668451278894) (lf 3154239495) (lf 3154239495)) (node (lf 33538930286629) (lf 117653516173364) (lf 33538930286629) (lf 33538930286629)) (node (lf 942187) (lf 1099000918718709842) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 12617023548) (lf 2023647) (lf 2023647))) (node (node (lf 828750302433935496) (lf 981891934036115520) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227824150620029098) (lf 1135012667536048192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315742795) (lf 76971720081420) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 990893079266000952) (lf 3326245) (lf 3326245))) (node (node (lf 1269903) (lf 119852807651344) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 1044940126843371540) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007157) (lf 93469494558756) (lf 2007157) (lf 2007157)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 117658683621392) (lf 11208351879) (lf 11208351879)) (node (lf 15906152589) (lf 1135002771930906670) (lf 15906152589) (lf 15906152589)) (node (lf 51133398278219) (lf 1004418177570586674) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 8707773021182350671910) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422724115) (lf 10939531316) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 136347495694388) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990819) (lf 93467615510536) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 120959835799626) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550643867) (lf 119859854393422) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187741) (lf 136347495825504) (lf 106115557187741) (lf 106115557187741)) (node (lf 1941613) (lf 91269397528596) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 8707809062073997606972) (lf 3309875) (lf 3309875))) (node (node (lf 1319069) (lf 981890277923356688) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385788735498) (lf 122606553071652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712114405) (lf 134151425392676) (lf 16712114405) (lf 16712114405)) (lf 3162467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 819740897712701468) (lf 6912598055) (lf 6912598055)) (node (lf 63228026216531) (lf 1004400584847409194) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 1044925280483311652) (lf 2039929) (lf 2039929))) (node (node (lf 13624254603) (lf 864780749122306076) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 9150566940944269787182) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605853) (lf 122608163684412) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 891806189405896746) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182836931262867980292) (lf 100066497658934) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362543159) (lf 864793389479493690) (lf 4362543159) (lf 4362543159)) (node (lf 1892455) (lf 666609715228344332) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 7305739413381651562546) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736280076) (lf 13087146080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 1004423672310235144) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943791) (lf 7305712375291212873748) (lf 16040943791) (lf 16040943791)) (node (lf 3473729) (lf 1062977062656868420) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 7046897703) (lf 9150422815860589019164) (lf 7046897703) (lf 7046897703)) (node (lf 16443482261) (lf 1564740) (lf 16443482261) (lf 16443482261)) (node (lf 141303956283625) (lf 8707628905994274553894) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1155211) (lf 819750800632234030) (lf 1155211) (lf 1155211)) (node (lf 1089973376418857106) (lf 963872580610506804) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827035) (lf 122608834773062) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 129754318340146) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 102265521045562) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 963875879816708160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 9003056040948131495986) (lf 3473693) (lf 3473693))) (node (node (lf 221207) (lf 85769423388688) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 1004393986301149204) (lf 1630403) (lf 1630403)) (node (lf 8255332403) (lf 909808494495481876) (lf 8255332403) (lf 8255332403)) (lf 3244363))) (node (node (node (lf 1105927) (lf 10939170832) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 85769423945756) (lf 12550758539) (lf 12550758539)) (node (lf 135804116164807) (lf 15838576735) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332411) (lf 6936804525309719674918) (lf 8255332411) (lf 8255332411))) (node (node (lf 11745222791) (lf 100066497314868) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 136347495546932) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925349) (lf 134155384815704) (lf 1925349) (lf 1925349)) (node (lf 1827007) (lf 127555966140476) (lf 1827007) (lf 1827007))) (node (node (lf 101165808402568) (lf 107215269396544) (lf 101165808402568) (lf 101165808402568)) (node (lf 1548349) (lf 7516979278) (lf 1548349) (lf 1548349)) (node (lf 8255266859) (lf 8707854071681992327180) (lf 8255266859) (lf 8255266859)) (node (lf 3457321) (lf 8707854095871248138296) (lf 3457321) (lf 3457321))) (node (node (lf 1564823) (lf 138546787024912) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 1004393987374891044) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727597867061) (lf 8560054952304818077732) (lf 68727597867061) (lf 68727597867061)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 10939531280) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129753781928076) (lf 9297978763947629002798) (lf 129753781928076) (lf 129753781928076)) (node (lf 50033349713947) (lf 1062972119552196658) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019293) (lf 8707908129171172032550) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5570453523) (lf 7516741684) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 1135043453861691444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852597349) (lf 9127362568) (lf 7852597349) (lf 7852597349)) (node (lf 141304157634752) (lf 14093582418) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 12550627467) (lf 13087146062) (lf 12550627467) (lf 12550627467)) (node (lf 12953559197) (lf 122606552866852) (lf 12953559197) (lf 12953559197)) (node (lf 1639371844329750628) (lf 7305676346494193844244) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359031) (lf 1062952873400926268) (lf 3359031) (lf 3359031))) (node (node (lf 303139) (lf 1135012667535654928) (lf 303139) (lf 303139)) (node (lf 1810635) (lf 1004396186532397094) (lf 1810635) (lf 1810635)) (node (lf 8121147479) (lf 7748434241857140441124) (lf 8121147479) (lf 8121147479)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 963856087936040988) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470404365078690807826) (lf 1004418177033715754) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077785) (lf 7748524313849688014884) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13624369291) (lf 963877533110681628) (lf 13624369291) (lf 13624369291)) (node (lf 63225610018867) (lf 1116988373153480750) (lf 63225610018867) (lf 63225610018867)) (node (lf 16980353243) (lf 122608834625604) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527037) (lf 9002956957358282653738) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537312403) (lf 1116992774085738550) (lf 10537312403) (lf 10537312403)) (node (lf 8120639541) (lf 102261024473146) (lf 8120639541) (lf 8120639541)) (node (lf 7986798663) (lf 738667309266403340) (lf 7986798663) (lf 7986798663)) (node (lf 3490065) (lf 9002839868166017318962) (lf 3490065) (lf 3490065))) (node (node (lf 103914654638229) (lf 136352529055856) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197728441) (lf 1004392886252634124) (lf 141300197728441) (lf 141300197728441)) (node (lf 70926084186217) (lf 9002812830075578630164) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178821) (lf 9002920943954426413126) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 7046733833) (lf 8043645193033766928412) (lf 7046733833) (lf 7046733833)) (node (lf 134155184259220) (lf 14094426194) (lf 134155184259220) (lf 134155184259220)) (node (lf 1153058410315284712) (lf 11140628518) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1286285) (lf 95662746484771) (lf 1286285) (lf 1286285)) (node (lf 31339638579221) (lf 1135009369000722484) (lf 31339638579221) (lf 31339638579221)) (node (lf 106390194929471084095537184) (lf 1004418179181199434) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 108863999754296) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 1135014320964337722) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 981890278326222912) (lf 103916399648923) (lf 103916399648923)) (node (lf 8121098345) (lf 7305739392490930634764) (lf 8121098345) (lf 8121098345)) (node (lf 3408159) (lf 945857082321043512) (lf 3408159) (lf 3408159))) (node (node (lf 516111) (lf 864786790262095888) (lf 516111) (lf 516111)) (node (lf 178125514752004) (lf 860285395295158292) (lf 178125514752004) (lf 178125514752004)) (node (lf 16846332147) (lf 6272640672762163413028) (lf 16846332147) (lf 16846332147)) (lf 3359055))) (node (node (node (lf 4764852231) (lf 107214597963792) (lf 4764852231) (lf 4764852231)) (node (lf 12684976293) (lf 1134992876326748188) (lf 12684976293) (lf 12684976293)) (node (lf 1108007568553853078) (lf 16376389748) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 828753596807315494) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035172900632860393480) (lf 105557411659811) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325524299797) (lf 117655261069364) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 14093533252) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946378251) (lf 107215269527616) (lf 1946378251) (lf 1946378251)) (node (lf 33539064504349) (lf 1135043453861691470) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906726091) (lf 6789140490831622602772) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 891816085010546748) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627507527822) (lf 1116992771199516688) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1908873) (lf 14966620196) (lf 1908873) (lf 1908873)) (node (lf 13724918087124272316468) (lf 11006410788) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3318163))) (node (node (node (lf 1188959098322862084) (lf 136350381572112) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433647) (lf 9297996778346138517550) (lf 1433647) (lf 1433647)) (node (lf 138003542139091) (lf 1004411580903374904) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 11409063978) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013707411) (lf 136347495456820) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 9298023804341949300790) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693637) (lf 120955406614536) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 14764703832) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 981902379597906006) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730652) (lf 122608834625599) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1941739) (lf 101165002326036) (lf 1941739) (lf 1941739)) (node (lf 3506487) (lf 9003074060844199149628) (lf 3506487) (lf 3506487))) (node (node (lf 1351843) (lf 1135026961187029008) (lf 1351843) (lf 1351843)) (node (lf 14832722061) (lf 1004403883113906214) (lf 14832722061) (lf 14832722061)) (node (lf 7986798647) (lf 6936804524210208047140) (lf 7986798647) (lf 7986798647)) (lf 3260781)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652258) (lf 1116978477548339228) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16309215443) (lf 1099000916034355242) (lf 16309215443) (lf 16309215443)) (node (lf 66527500640313) (lf 9002956954059747770404) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944059559947) (lf 107212853477404) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 864791188308672564) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2072797) (lf 5906137151) (lf 2072797) (lf 2072797)) (node (lf 9445872513899808129212) (lf 101167015591986) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537312389) (lf 864793393975787578) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 1116994970223247418) (lf 16711622839) (lf 16711622839)) (node (lf 15638257863) (lf 97865930522636) (lf 15638257863) (lf 15638257863)) (node (lf 3227925) (lf 891810587452407858) (lf 3227925) (lf 3227925))) (node (node (lf 6936696433977169445004) (lf 1135043453861691459) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545760) (lf 122604942295052) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1657395039200706664) (lf 7305757411287486660628) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293509) (lf 9002956974950468698186) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 9298023790048298139676) (lf 1400875) (lf 1400875)) (node (lf 65426915254355) (lf 14765514844) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153058410315186360) (lf 120957419880486) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3154255887) (lf 963865988708352046) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299827) (lf 105559559241780) (lf 64325524299827) (lf 64325524299827)) (node (lf 876645) (lf 122609640079442) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 120958627840056) (lf 2056431) (lf 2056431))) (node (node (lf 10805747849) (lf 107215269249088) (lf 10805747849) (lf 10805747849)) (node (lf 138001394393243) (lf 105560633245760) (lf 138001394393243) (lf 138001394393243)) (node (lf 136355080093924) (lf 7748479264659274694668) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178789) (lf 7748542339243313807416) (lf 3178789) (lf 3178789))) (node (node (lf 1319055) (lf 1135002771930857488) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 122605479165972) (lf 1630279) (lf 1630279)) (node (lf 16577880243) (lf 6936723459416915230756) (lf 16577880243) (lf 16577880243)) (lf 3490127))) (node (node (node (lf 9597689991) (lf 105557613084688) (lf 9597689991) (lf 9597689991)) (node (lf 15906349227) (lf 981880382318608430) (lf 15906349227) (lf 15906349227)) (node (lf 189124053770326) (lf 105015306387506) (lf 189124053770326) (lf 189124053770326)) (node (lf 16846315707) (lf 846767995316830246) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224996691971768328) (lf 13086867508) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93091568025198314593337364) (lf 119854284357684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990891) (lf 6936714436824497684488) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 15838576708) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107127827) (lf 1116999922857476160) (lf 6107127827) (lf 6107127827)) (node (lf 68723839311925) (lf 119854284406874) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846250187) (lf 7748371182666264117268) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 9002902924058358759484) (lf 3457327) (lf 3457327))) (node (node (lf 6509830173) (lf 102262098051088) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 122606552907812) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712114419) (lf 11006574628) (lf 16712114419) (lf 16712114419)) (lf 3473761))) (node (node (node (lf 1006739467) (lf 783715955829489692) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 9298023799943902789678) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675210) (lf 1004423675531460664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 127554758180906) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013756563) (lf 837769597188259894) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 963870383332311094) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778560549) (lf 828737102790721544) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 127558113624156) (lf 3326211) (lf 3326211))) (node (node (lf 18143888187405) (lf 1135024766928781398) (lf 18143888187405) (lf 18143888187405)) (node (lf 516143) (lf 14966390792) (lf 516143) (lf 516143)) (node (lf 1957999) (lf 115458653700116) (lf 1957999) (lf 1957999)) (node (lf 3440955) (lf 1098987168514752580) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 138546787516432) (lf 1351717) (lf 1351717)) (node (lf 15906611341) (lf 1004413778718703654) (lf 15906611341) (lf 15906611341)) (node (lf 16712130775) (lf 9002839860469435924516) (lf 16712130775) (lf 16712130775)) (lf 3375473))))) (node (node (node (node (node (lf 90119) (lf 3506545) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 783712104586002460) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 1099000915765919782) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577781943) (lf 9002857874867945439268) (lf 16577781943) (lf 16577781943))) (node (node (lf 9597722763) (lf 878301993364799516) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 963865985285799982) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810525) (lf 1004411581171810364) (lf 1810525) (lf 1810525)) (node (lf 139105067245757) (lf 7748461266753439596586) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1243008891726479364) (lf 963877534855512118) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35737953558581) (lf 1116992771199991862) (lf 35737953558581) (lf 35737953558581)) (node (lf 15906676901) (lf 9003056017858387312648) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 134156257230956) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569869) (lf 1117012567442522202) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 1004413776705437704) (lf 1581121) (lf 1581121)) (node (lf 7449927759) (lf 134150351650836) (lf 7449927759) (lf 7449927759)) (node (lf 3375425) (lf 120952453791812) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 2617548809) (lf 7084387479601361141788) (lf 2617548809) (lf 2617548809)) (node (lf 16443482323) (lf 14966784056) (lf 16443482323) (lf 16443482323)) (node (lf 136905775554793) (lf 9003074047650059616292) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1206980094371930116) (lf 1135014318951071772) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 837769598262853778) (lf 1135007169977434164) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778331) (lf 134155384815684) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 11946098738) (lf 1007735) (lf 1007735))) (node (node (lf 1237127) (lf 981891933633462330) (lf 1237127) (lf 1237127)) (node (lf 67624059232283) (lf 105560633098304) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577781927) (lf 9395961868) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 9002956961756329164850) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615890572) (lf 963856087935844368) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 581699) (lf 1062972117002059788) (lf 581699) (lf 581699)) (node (lf 7986896979) (lf 81369766592532) (lf 7986896979) (lf 7986896979)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 89620666875920) (lf 10000375941) (lf 10000375941)) (node (lf 12550791339) (lf 981870488190664732) (lf 12550791339) (lf 12550791339)) (node (lf 65426781003847) (lf 15571083368) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 6936777503711955402790) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723143) (lf 1116988376039227438) (lf 5301723143) (lf 5301723143)) (node (lf 33538930286613) (lf 119852807864372) (lf 33538930286613) (lf 33538930286613)) (node (lf 876579) (lf 122610311200856) (lf 876579) (lf 876579)) (node (lf 2023615) (lf 108864268189756) (lf 2023615) (lf 2023615))) (node (node (lf 87970997764232) (lf 105559559241763) (lf 87970997764232) (lf 87970997764232)) (node (lf 9224227824150620029082) (lf 9298276011418640646208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315742763) (lf 891789697939456012) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 1044936275599753272) (lf 3162407) (lf 3162407))) (node (node (lf 1564827) (lf 6442876944) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 1062972117538930708) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528306159669) (lf 7305676355290286866468) (lf 66528306159669) (lf 66528306159669)) (lf 3211609))) (node (node (node (lf 13355835527) (lf 117660831105040) (lf 13355835527) (lf 13355835527)) (node (lf 15906349197) (lf 819750796135940142) (lf 15906349197) (lf 15906349197)) (node (lf 67626206978123) (lf 122607492595762) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 1044926379995103270) (lf 2072701) (lf 2072701))) (node (node (lf 5570207763) (lf 13087014964) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 138546787385396) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929278100447367282850) (lf 97865662087176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050873) (lf 127556905664586) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698127515) (lf 10939531342) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472891) (lf 138546787516512) (lf 139101174472891) (lf 139101174472891)) (node (lf 68727060930667) (lf 6936723450620822208532) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375413) (lf 9002956967253887303740) (lf 3375413) (lf 3375413))) (node (node (lf 12953329821) (lf 105559559241744) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 1004423674189283364) (lf 15772377291) (lf 15772377291)) (node (lf 16980549861) (lf 6789203550022498926628) (lf 16980549861) (lf 16980549861)) (lf 3260771)))) (node (node (node (node (lf 1106053) (lf 3228021) (lf 1106053) (lf 1106053)) (node (lf 3691307015) (lf 837755296490618908) (lf 3691307015) (lf 3691307015)) (node (lf 50033618214931) (lf 122606955561002) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440393817) (lf 1062939679261229092) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11476787339) (lf 878307490923020316) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 95665028595758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057693) (lf 1004423675799896124) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719037) (lf 945849385739649066) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1243022086335799300) (lf 107214598307894) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 8120639543) (lf 864793390553235514) (lf 8120639543) (lf 8120639543)) (node (lf 7047274567) (lf 7305577262904345001996) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 7748461271151486107698) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736230924) (lf 136352529055840) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705601568) (lf 1062972116733624328) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911023) (lf 7748434233061047418900) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 1099005860212703300) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 7046750217) (lf 9297996768450533867548) (lf 7046750217) (lf 7046750217)) (node (lf 16376365266) (lf 1826884) (lf 16376365266) (lf 16376365266)) (node (lf 141303956283577) (lf 97867675353126) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537246853) (lf 837765199141748782) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 102261024309300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827031) (lf 1004423676470984774) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 134152364916786) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 107214866874426) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 963875880890449984) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642343) (lf 134149814779916) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 846777890921480248) (lf 3490077) (lf 3490077))) (node (node (lf 221199) (lf 1116978477548142608) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 1004396185324437524) (lf 1663171) (lf 1663171)) (node (lf 7718199347) (lf 990873288056700948) (lf 7718199347) (lf 7718199347)) (lf 3260747))) (node (node (node (lf 1543577607) (lf 4496719888) (lf 1543577607) (lf 1543577607)) (node (lf 15772115115) (lf 1116978477548699676) (lf 15772115115) (lf 15772115115)) (node (lf 1108007568553951430) (lf 15839518828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255266875) (lf 828753595465138214) (lf 8255266875) (lf 8255266875))) (node (node (lf 95667109314694) (lf 107214597963828) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864341) (lf 138546787237940) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990885) (lf 1062972122370768988) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 129754989428796) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 101165808386184) (lf 105560632983587) (lf 101165808386184) (lf 101165808386184)) (node (lf 35738222026805) (lf 136347495694414) (lf 35738222026805) (lf 35738222026805)) (node (lf 7181262891) (lf 9003074034455920082956) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 8707908139066776682552) (lf 3162411) (lf 3162411))) (node (node (lf 1826967) (lf 864791188308672528) (lf 1826967) (lf 1826967)) (node (lf 1908935) (lf 1004396186398179364) (lf 1908935) (lf 1908935)) (node (lf 68727329300533) (lf 97867541135396) (lf 68727329300533) (lf 68727329300533)) (lf 3490139))) (node (node (node (lf 1122313) (lf 13087014928) (lf 1122313) (lf 1122313)) (node (lf 129754989936780) (lf 837765194645454894) (lf 129754989936780) (lf 129754989936780)) (node (lf 67626072629275) (lf 1098983324385181746) (lf 67626072629275) (lf 67626072629275)) (node (lf 70926889558125) (lf 9003056034351061729318) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 82814444134824463330082835) (lf 13087146036) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 9150422830154240180278) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047258181) (lf 108860778528776) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 127557442535506) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 136352529055822) (lf 14698111115) (lf 14698111115)) (node (lf 16980123837) (lf 1826879) (lf 16980123837) (lf 16980123837)) (node (lf 1639378441600868458) (lf 7748398204264028389396) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408183) (lf 1098981670956761148) (lf 3408183) (lf 3408183))) (node (node (lf 319523) (lf 117654187327504) (lf 319523) (lf 319523)) (node (lf 1941707) (lf 12819152934) (lf 1941707) (lf 1941707)) (node (lf 8121147447) (lf 801730899531415588) (lf 8121147447) (lf 8121147447)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 981870486713958428) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512451469747699730) (lf 122606955724842) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077753) (lf 9002902910864219226148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624500363) (lf 981874339434151964) (lf 13624500363) (lf 13624500363)) (node (lf 63225878454323) (lf 1135002771931398190) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832853149) (lf 122609103093828) (lf 14832853149) (lf 14832853149)) (node (lf 139104664395965) (lf 990885382684606506) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537312389) (lf 1116999922186387510) (lf 10537312389) (lf 10537312389)) (node (lf 8120705081) (lf 9150566947541339553850) (lf 8120705081) (lf 8120705081)) (node (lf 6912794663) (lf 7305649320498383061004) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 846774592386596914) (lf 3522833) (lf 3522833))) (node (node (lf 121508719763613) (lf 138549404860528) (lf 121508719763613) (lf 121508719763613)) (node (lf 141300197728417) (lf 14966423564) (lf 141300197728417) (lf 141300197728417)) (node (lf 1657386792662171752) (lf 7305739396888977145876) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3195205) (lf 9002956972751445442630) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 7046897673) (lf 864776896805077020) (lf 7046897673) (lf 7046897673)) (node (lf 16376365204) (lf 14966997074) (lf 16376365204) (lf 16376365204)) (node (lf 9445854497302812360888) (lf 111061815083046) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1171471) (lf 95668451000366) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 105558351282228) (lf 64325255864371) (lf 64325255864371)) (node (lf 12987084341976450695200) (lf 122609103208522) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 111063023042616) (lf 2105567) (lf 2105567))) (node (node (lf 10134659209) (lf 105558351282211) (lf 10134659209) (lf 10134659209)) (node (lf 138001394393267) (lf 981890279399964736) (lf 138001394393267) (lf 138001394393267)) (node (lf 13282196226605860044900) (lf 7748461250260765179916) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473695) (lf 101160975892536) (lf 3473695) (lf 3473695))) (node (node (lf 86441664369572614215221262) (lf 95663954444304) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 1004400583371014164) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443662547) (lf 91270471270436) (lf 16443662547) (lf 16443662547)) (lf 3408207))) (node (node (node (lf 4764917767) (lf 102265520603152) (lf 4764917767) (lf 4764917767)) (node (lf 11476967565) (lf 9298275991627431346204) (lf 11476967565) (lf 11476967565)) (node (lf 9076798001593970114710) (lf 860288695843356722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 8117396146029278461990) (lf 16980599003) (lf 16980599003))) (node (node (lf 1224988445433233416) (lf 105564055535668) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987297813) (lf 1117010363385823284) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990887) (lf 630578719186059272) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 720964) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959660571) (lf 1116998268757737507) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860085) (lf 9150566962934502342742) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906726059) (lf 6936714443421567451156) (lf 15906726059) (lf 15906726059)) (node (lf 3326251) (lf 945859281344299068) (lf 3326251) (lf 3326251))) (node (node (lf 1318945) (lf 864793387331960848) (lf 1318945) (lf 1318945)) (node (lf 15570878600) (lf 1004400584444756004) (lf 15570878600) (lf 15570878600)) (node (lf 13724936101522781798452) (lf 108862657576996) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3375457))) (node (node (node (lf 1122439) (lf 136352529055760) (lf 1122439) (lf 1122439)) (node (lf 61026049810471) (lf 864786791201767470) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733439131) (lf 1004413779926663224) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 111062083518506) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161191059) (lf 136352529055796) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 963870381587415094) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315693605) (lf 127552476479496) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 15570108504) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 117660831187030) (lf 15944730714125) (lf 15944730714125)) (node (lf 532543) (lf 1004392885984198664) (lf 532543) (lf 532543)) (node (lf 16980484325) (lf 103364025614356) (lf 16980484325) (lf 16980484325)) (node (lf 3522871) (lf 909835981346619460) (lf 3522871) (lf 3522871))) (node (node (lf 1368227) (lf 136347495694352) (lf 1368227) (lf 1368227)) (node (lf 1941725) (lf 1004406082137194534) (lf 1941725) (lf 1941725)) (node (lf 7986667575) (lf 7748461263454904713252) (lf 7986667575) (lf 7986667575)) (lf 3309933)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 1134992876326256668) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134419) (lf 11945893938) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943320) (lf 990882084149723172) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 15944059559941) (lf 89620667564060) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031319405306755432466) (lf 100060793061428) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810589) (lf 14965997636) (lf 1810589) (lf 1810589)) (node (lf 9335178535360133824700) (lf 103366038880306) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237015) (lf 878307492936286266) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 9298276008120105762874) (lf 16711688377) (lf 16711688377)) (node (lf 15638257831) (lf 101164465455116) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 945853783786160178) (lf 3277077) (lf 3277077))) (node (node (lf 8117288054694580748428) (lf 1135043458626453624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231151776) (lf 1004418175020449804) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990771) (lf 846758099712180244) (lf 1990771) (lf 1990771)) (node (lf 3342661) (lf 1098989367538155594) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 1116978477548552220) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48934106587159) (lf 14967079004) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410180968632) (lf 127554489745446) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5301739535) (lf 981880387217866798) (lf 5301739535) (lf 5301739535)) (node (lf 29140480991253) (lf 105560632983604) (lf 29140480991253) (lf 29140480991253)) (node (lf 942181) (lf 1004423677276291154) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 127555697705016) (lf 2056415) (lf 2056415))) (node (node (lf 12416458901) (lf 963875884313002048) (lf 12416458901) (lf 12416458901)) (node (lf 102816351084699) (lf 1116998268757999680) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925227) (lf 8707709956493916209164) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 909828285704781880) (lf 3227941) (lf 3227941))) (node (node (lf 1564833) (lf 102258474123280) (lf 1564833) (lf 1564833)) (node (lf 56630687948871) (lf 1004411578487455764) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846315731) (lf 747687704002871332) (lf 16846315731) (lf 16846315731)) (lf 3539279))) (node (node (node (lf 10134560903) (lf 107215269134352) (lf 10134560903) (lf 10134560903)) (node (lf 15906201741) (lf 95663954493486) (lf 15906201741) (lf 15906201741)) (node (lf 1549304248956297302) (lf 122607492431922) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846250203) (lf 8560136018197622521894) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 117660831105076) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1117012562409111604) (lf 1499191) (lf 1499191)) (node (lf 1925315) (lf 91268592222216) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 16375513156) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107389979) (lf 1135012670153392192) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311901) (lf 1117012562409160794) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250155) (lf 738671708655091732) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 7748542341442337062972) (lf 3506479) (lf 3506479))) (node (node (lf 4362346513) (lf 1116994970222805008) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 1004411579561197604) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980549875) (lf 120957285662756) (lf 16980549875) (lf 16980549875)) (lf 3490145))) (node (node (node (lf 2885787659) (lf 878297595318222876) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 963865983540903982) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191345281055680184474) (lf 1062972119954849848) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 129753781469226) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161240211) (lf 878304194132918326) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 9150566945342316298294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906709733) (lf 8560136001704948105224) (lf 15906709733) (lf 15906709733)) (node (lf 3490055) (lf 129757136912476) (lf 3490055) (lf 3490055))) (node (node (lf 33537319477261) (lf 119857706958938) (lf 33537319477261) (lf 33537319477261)) (node (lf 1581247) (lf 1004400582565707784) (lf 1581247) (lf 1581247)) (node (lf 7584211051) (lf 9932832788) (lf 7584211051) (lf 7584211051)) (node (lf 3473723) (lf 945866977925742660) (lf 3473723) (lf 3473723))) (node (node (lf 3557072901) (lf 1135043453861691408) (lf 3557072901) (lf 3557072901)) (node (lf 129757137682572) (lf 1004418176765280294) (lf 129757137682572) (lf 129757137682572)) (node (lf 16712130743) (lf 7305757420083579682852) (lf 16712130743) (lf 16712130743)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p29525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fc82590f5143a044486890b5005143d61bb835f03b6415c3c5881d0e9608e476290eb1da143ce86b8ac111e643c40948127064208842658205008a052a878d0ed21df287405a81e50db20ddc0ce816515660d4c1c5878b103a1d2c11c806f028d43b61bb86d915ca123c80b50e982ca0672870c21b043a003c2658204a1bf2bb46db8e3121c243a4560814121be398472d8ce121d700cc87350e9827e0e7a870d0d7158243a41af8353143a2acc0f28165033a099487050e99cc2396c6b3803d21cf17541dd90e58f3a204a871c0e50771438672086731c85437e1af90dd8232287286dc1e7073d436619090d783d20e7a86ac5d50212434e8338812a1a3019486690268c7f018431f42858d9e0a140ea50cf80d614a41e650cd819a032c01450cb89b2007481350c9870617fc09482fe9b03360476581811a51431e09590aea18b076c1a890c382ae062a860c1dd0fc6062c398c7930e6142fe32c83448973129425c50bd870604a417d50bb8fb6206e40e881aa173147c29e50b78d661aec34c43b9874a00f40859061077142d60b181d4a1670ec421950b182c602a40ce50af895e18141e48454a15b12bc7d890a50c0a11521a3c381068d42ae0dc81c3028942a62a3807f099209043f587578f0a1d5a853d0a3214b018411050a38a4e148c36750a1848e0d1214ec1f30539427e0f28144a13b19641a3509b8dd20e7284cc1f70a3e087284bcee31f62390a7e5c59b0eb33f2c3ac5095817a09f21a4c3810691424e1c08659069142460b281a2a11f1b4c2e6867c851b0e14146508d86fe079c1cc508b83e201fc11f50898b1e1634273508788761172842c1f100fe090a841c3cd07ad420635d86b10c7941fe83d907f045e3c0c3788e7ca0ff39043788e28a0fb1b5433e507b9c6a08bc76d50798256114a83bc3810b6a16e41a54fc18752153c7e09072876f00e41db50758372070c0a3507383e202141215071a0d641be2db84308de313d42a383a503e201fc01c86f08f3b1f543ce506d8372070c0a6506b8a1217a2834c0e700760b5c7f08fdb9fb6042a833c7d50e4141960fd812701f2088426b82aaa0c7141434a85e8a0c31e7c391c7850e45417e26684cf0cc93ec62948fb0a0bb1ba434e505b8b0a0df405e827a86e30dc482cc6e9073d415e36c838ca0ab129437084b6a0a70e941dbc4f5076d1f0e27987c2a0a31694072810b053a413e3b1871aa09b194c37386cea0970eb425783cca09318ac31986cea08f0214120476390461d8a822c1f500960812821d04309f613dc7c850439c1e13cc708414f9baa089c71a414b829606ec0a7504182021092175c37b05d51c0601983b700ea1c043cb501186ee404281fc033076d019e1d68067079940f61778fb0a0771e1c81cc8350eb140de6a882271ac940d63ec903390561ca2818c1e9205f04ac0a6502d8dc212942c184092057166c814cfcb0f69194e32a865309cd409e0fb821e9f6307dc7d8502586fe1bac18d83a0a0470dfc1d050218a02178c29e501f8a0218c429e501d82b211ca80dc5850b3540662c2820904f9108632d84210901405e25281e3202212dc80ac78f0fbf1f843ef501386f60c34808c1e30721403e02380f10051403609481e906320532805c65102be0cb2804c4ad0702198c3675007840a012c21b41a78b86040415541a5834a06e40d34ffd89923ff42b8410d8586039408650058a2e01641e34701904a1c02801c2d3040518fe03583d68c7718fc359863aa0033fbc39f47f38ce215c237ac6f50fe615b27ffc7a10f290ece1d283b29ffb1fc441187e49ff707b401b82029ff315142b643bb874a0eea7fbc5470ad93fd60f281489fe70edc2b88ff18f323fbe40a87f29cab08a472a4feb8ce6175a3a7cfeb0e9d1bc6121874f0de21e541dd4fed8c1204d417f47a98f523fae41187949fd304f409b81d49fcf13e401e83ba9fcb170433182ac9fc7039c0864fe189f60b5c1014fdf8c1204d42294fdd83ba06dc25a8733106a1f5a387c0db105220ac3874fdb8e821c7e3fd871e9fb306dc3e6882b0e693f5e05287058f52208c3824fd58c4e18b43674fd3837a06ec14686c3060115ce32b84808adf15cc25e856e9fa304fc7e7c13903a903ce2a2857081e303cc07881d49f8b1d8c411880c8d430e14145469f8d3e1ac43504fad83f63eb2002c00500023f127e6c6af0b3620cc7e5c8350ff93f2641187a88f431bc43d04dc98a8e15146e447ab90461d3a3d1c7a30f553f0e2a38fc28f8719cc2b846f78dee1f0a3f6c50f07891bce37987ec8f471bcc3d14fc78c2a34ba7e2c54507c13f0e3f885709f830f8437d87549f7f15c47dec7a910461fc27ddc6d50b351ec669082631a590a1e1c282868df71bec3d8474790461d1a3a8c8150ea13ee606e8fb78fba1c4e4028712826704bc0998028825b04c409680289f6b049c0928028873f0dfc1cf4fb3817a036a7d8c06b04410e3e1bb838e9f5f03d41554af386220c541848af29f5b03d42dc82aa9f5306ec0e181a29f4b06f40e281a29e133e947848fa91c0e0acc78d4fa59f4a0b2415882c51be53cc679882c9058a37927d5c6b90d6205941a34fa9856e0b346f44fa79ba60b0474f4f099e123e967d282bd05a6379a7d2cdfd05723c52798cdd105a63b0a784cdf51e120b0479843b5874a0ed27d1c1e30719) (ReplayFast.packedGroup 6 0x1f8402d472f8fc21cba3dec7e10f791e163f087ce8e2b1f8438a41238f0a048a006c78500191d163c287448e171e1438547038f0a1c0a37cc7d50df11f4e3ea87d28e131f543844803900a200a3ddc8050f751d76402875c8ed720743b547c5903a1f12077c82b01dd1fee41588288f9b20ac3e6477b90561dea3b4c82b0ed11ce641a87388dfb20d437e47cb906a1f2a3dac8350f691de641a87788edb20d43b647eb8ff620423e4c7fb0f911eb640a87ac8e0f205438347c7904a1f1a39bc8230e6d1bbe41186ee8f83208c3e046af90761aba3f4c83f0d5d1f9e41b86ae8fcb20f4357473b90721aba39cc8330d5d16c640585b089931f9c26447378fca1322399c7eb09911c963f484c8836f1ce40db47198e6e06da37fc73b036d1bf639981b682471c9409140ef8e3203ba02dc6ff00b5003637e800c8df31be400646ef8dde0032394c1dd094a12dc3ec882b0e52055c0c588290c9219f43eb88350ef20b0c196500383da13cc801433186f20cc2194c37906510cb61bc832c865f0de41974471894e11c2225c4a9089510162558404881312ac20443df87520f7a1f1c3a907c510661d58418896b129425a44b3894a12ca85fc381217d15ce2568572a1370dfc84d50a583ee429283cc4af20f142761c0909ca07b14a481e50c983c24152808c6e5202141ce2a79072a083170c8204fe7874a3f9a7fdc4f71ff53f960fd8fe4a0170de48055005874e4012210c4ad08410a261c28288851f0e14147420583ea081223ec4ad08f90fae1d783ea9f5f07ec7d742fd87060bf2180c38306010c0e1c1830286970e041a5434587020d121a1c381068508860fb8220843b07dc10e422383ee088a153c1fb054d0aae0fd82aa884b0ec4212421b83ee086a22bc4af08ad1156257845488a712bc22942fb87060bea17fc38305fd0abe0fd82ae855307ec15442ad83f60ab2129c1f904a50f361d683cc889f12bc2274451895e11421cdc37f07350e761bf839c87330dfc1cc4485895a1212240c4ad090111fe256847e890712b424150ad875a433a84bc31d219141fe284904486e3079c1b84fdf895e3f7a0d3c1fb034d3fb61c18fec9aaf0c6450e839302820dfc1b190ef15651d3609390ea8e970c64552859f11e60d8c55982a90536373a1d0c065204d0a663a5837f03d20a641d04475823e04a4095907f15490a663a582991aae23cc18c8aa506f6425c23a806f027636dc11c90ad21ee1d3223ac1e906fe36dc7d88dd71aa22f544798aed028e377487e81cb024e419456b828b0442373c21d84cb09aa135c85180e51bb617a419d866508ea379485a90d4a12f050484b90dca1df055c1a68077139607646db8771954a0dec47990fd15ae12a42fb812105da1dd43b887e1103a1ce43be81b7065e02dc11e828b84360884291828aa1db10ec56b50eb9f62088428f83d6a12f2bb466d9097216b43cc6ef5097885a37948758dd4a0ff2b5c2fb82eca0e304a4828c119028d1d2e14c8dd11aae0a64190838305be2b0457686d9069a0ddc1c5878b103a1d2c11d852d047201bc3c88793106223c46db82ef1b9e41fc12d9071016a41d46a88a1d06ea0d2c01790510c822b94247867ca0ff0c84094806f15da2b0436c83771a2641c40a38d5103ca28745728183202d41c61908bd500de23dc479811b027e0bdc1c183d70a52437c08c90b506e91d266f286711bbd1cd639a81b6843f132c281863f043d0a664798d57069a2bb43a4906b0a1216e4102904520e2011484b84870532052a3a4cd57069a2bb483f909706fe07a41d0834d11e6425c18c8433086e069c24382998e920c6455283631566359471a8e2f05320ee23a4c319154a0dec0f488f321fa2b5c1b684a90bee048450e82ed0eda1dd441a87e10e4e1d2439c8319154a0dec1a683631566272c0ab81d9031a06dc0688238a12f2b041bb86d907161e2c40e874b047201bc0a58321025243b40a381e5143941fe4798d5700960814283850304aa098483f837f03d20e840a0831907ae0ef47d88cdf21de425a83fc4cb069a2bb456083770db20e2c3c5881d0e9608e483f8ec321d63aca83fc8f711e60c841c1907ea1df43ac71a50df81ee03c483c8066a0ff01bc1eb813f0232044c1ba8323216a41fc68d50b5a1a218fc014904b02da3f3a701c03d077537d683083ba9aaf437c85a8aed1c06435c6ab4de981ce0ee26abc8f711e62b046ab8df502960d7c03c8a1d03ca42c47da81489aaf2b0436c8321025243bc16f83771b7a355c1c582ef0f1637a440e80e50e960a7411c8765005e1c863ea87210215380e576842d02322874701835f21ae2b0287ac5010a7a43c626b85e8a1bf42d45768509208a23cc10280450296435c5608321025243c285acaed21be42d487a50f9903a1d2a87acdd121ea435c87c50fd825642b40a350fb903a1dc287ccac106421b6416f82ef05ea43e4877c35f21dd43e61bb88f11c0e355c1c58de90f1620743a58239005e414287acdd1027e0e7c87a50f795ae20142fb81210ee60bb287ac10315820c8417790dd06ee0d7c0ed90570f1e1f843978e03090e43140c58ab302a205641a3866315bd380e70190f3891e2b927e2cfc5053942d657690df21e6435c56090b521ba0d7c75850b595da437c87990d7158223cc02582050a06132c47b83210272050409f838307ae)) (q (ReplayFast.packedGroup 6 0xd8c559837902ae062c08184a513962b3405f91250dfe01bc08f8144a213056424684758c8e11ca108c47506e62ba4108834d143a442456081db0dc645043c7878d0e2a200c4e58acd225b02fc2c180db046a166a884c36f08e92b5e0ee912c88eb2ba4108834d15da1b548848ae515ae2b041bb81e3071e1e3c3de90ef090e11d44e5514383ca450a23ac6d5016a0da4559864908ea2b342b29145817e160c8978406a28704640cf4ad786da442223ac4a513962b340f080bf0b06166440088070ffa43ec3ef87150f7a1ce425c80db081217ac220822704620ef456b847508a9442610881fd15d22bb436a834d143a2b9424781dd096e43bc8848ac08d4b201c2cd459d82e2198c24145978b3a1a942cb514183b644fe371838ea27b0f64895c56507fd08461088373225544ee06d91398e2a1e3a89bc6e5071d44ae8958ae8a26b0114102512b95ca1b8410889cb143a44ac24381dd22672b342c180bf069a0dbc2bd8ac1071e1e3c38a87bd01b2101c898c09b225f0f641ff45778aee179c34c512b943a2b948958210a25b432481a818ca25707741a690ef06de2b02877c6e521dd44a60a581290641449e05f8406a24b2ba456690c9017e1d2a891c8030b35448687283b2a23f43942ec511d8cae120a88dc7911011446602290d4a22f444425c51158b06166a889c4b722231f7c403510f8f6a1c32886c58b04f9442e3da8408a2131f643fd90330fae1de41a683631566055c324832f031a19fc11e809b0aca09b2883c0db220b41942cd51038e261cb286fc6f70f3542d61b182ac91ef191c23848f3817e1bf2108d0df1582440c1088aed11ee23cc85a510384222bb447b88f3060a437c5608321070604a40f28ae52206121c2448adf023212b40b38147086207540cf807700f2108c0438028a2071b6441b50df86da084686f821120e144060e5814ca1ff12d487ec67f21e71fec3ec4aa5a1921d2e7db80da842328745768ae5091e1b5c1828211106e2b02108ca1d15da2b9424782110b3e0c643a5906b154a190c2cf834d06c62acc154815705363aa4757832d0b461e043c2849308e22b7a3a5c74b042142561178de084232bb447b88f30422425456090f3216b079457290fd090e122485a8adea1fb2bb436c81e3069a43ba87bc0bf159943ce84a90dfa1be2b02877c38f202f405c3c750ed877643ae3ce87248e671d5c39950df943a076c57686d9069a43cc1c7878f202e2b9286ec04b21ab140c10250d19d8239cc75986f11a3d433e0b38adea16b04640b3814b0292067c03c80ab1f69017e02e805f03a942a608a8028a14f1be439250a189fe14f284ac21120e307a48114fb99f724322834c1b70fc9419638b8808a07f13e48734ff389fe42e2108caed060a084456083210db204a47f9903f208e01e40a082050a122b9441b8487086d411e0f29050a07f2b041a6830515da1b641c5878f0fbe28740ed8aed143a43cc25b8ae49fe70844560830515da0c8447b88f3207e0794823807700f205045728ff3090e122456f81670862067c2119057815600a27f9c6d91fe5411e0f29070a07f2b041828a1d15da1b6485a84871fe5407605f80da9fe720dc572421186da084214cc11702224332108c2990726084480e825509d20814022820711ee23cc18c8ff3154a0824531501d943a2bb41a689cb03b242d4243836315ca2acc36b86491fc220bc80bc7df096d404e6ea84f91bc9401e36b848f0969084650e8299040e2bb418c8aa506f608245318211200e01bc4e581d906c60954559828705122ba40ab8649016e15f436a8acd0956036c38686fd05ce1ce2803c39311ee23cc12a8ff3850e0a240e981cb0d86163c0a3804b208a43342818fdd07ad084614c8319154a08241088a1d15da272c85a848715ca1b5c0ec834d11ea0d8c55984b70c92055c3eb87d90ef240cc3fd832f031a3f4c33f47718f061f8a3a6c1010b860ab214cc393060a2bb41a6829909d21d34102904504c60db41b1800f143a2acc324815706fe0c144e581d906321dc472084f51c69355e67c84f519d91d361b6839315da0c643a6831906fe0c146ab86410c8e2b7c256883f1b6d1d366db8a1d15da23cc7d8874d028e377485a8dd70852376c22890ec9fc319f4279867e9fbb0e1486f4285870a0a127e9c1f121513f062528fdc9f670e947f9428b83ee0a2a7d1c1f721d5087e0fb821e907f07dc8534701874a1c0241ec1f5200d20ee0fb90d0907300bc08547f389e61fca41bc377202d20d60428fc090670df484a482b870a4282414c12920c920961bb9056904707b4834481d874a40fa40ac54f208d2046253901c901706fc7e947ed874e1fb2402c03b1fc11f863729012821b00f4086439186ee0e4213dc37d04f5090e0f88242848b07c4122424183e209021f2c3a907c91f560ef8fb2896f129425b43c7874e0f1a176c37b05d9084e0f7821284fb0df413e427986fa09e21f0c3a907c10ba61bd82e886570de4195423f83e208fa101c1ed04050a860f982a0853f07cc14f47cf86ee3e8a1c6c37707190e2e1bb838a87130ddc1c44793807a0ed220bc3ab082d0f0e1d383c2878b0e9c1e244138756104a20ac3ab082911ce2538472880f12ac20346ff8f261bfa3c8c7930f211e0e3c987828eef1e4c3bb47618f261d8238bc7930e2d06de3f081b680b7) (ReplayFast.packedGroup 6 0x1424102521987060e1490bc061043548562c28598a4270d74412521186f2192439c51bf837a07148df515b8dc6077c8ad520f83f207dc14445bd8b8216f233fc6490cfd466601490cd233148362ef85e72111468629691a107ad1966064865889931bdc264520b8256051a239c7df0f0a12dc0d48472a367122432386d703ba2b341b091b2a38b078405f91c5097148260f48398a40f05c43318480a40b1b9c2f18638a36b1b5c8da5203a2720e42900c1570c920cb28ffc36b212547f63038302a3f71b5c24484b6a3f30db41cf4ecb83c23b2a8fbc5f702420bb28fac77b0fcd47ce1188de0a3e313f41dd4683a1e61a0a8f7cde304663c0a8f6cce91d7e08d46e851eb90061cb2807c08b03f2403a88ac535222947a61198ef6a3cf04d422b51e58c8e452a8f1c5ed0c4505860b0819c81f703fc07d81d4a3c3106c22751df870205940ea505183ca047482850e589f20eec87285d0a35704848d5513783c644da0afc65102bd47760ef905b0dc640e43c3839094c71ce453151db8b0a02f4393872d20721c4c401917aa3b302fc0ec8acd23af3edc06c51d5824217dc0db877505d5474e066821505194746089811b00512b0656080d8a39f106c22951cd8a0a17a28e5c4230861472614381cb060546768ce818aa38f0b0467d51c5880e470e3dd87dca3830bec30182aca37f02d40ce500b8526402a8dec293065946c609091b0a37703d415351b9826a11528dbc12b08a946d625a91b3a1e619f28d8c4a906f217dc14991af85d61ddc3f4514b8dae452a8d6d0cd051946a68d4841b0d76120282bc3b1075e11fa08ec49f0386049c0929143023a415a8d5c5f705d546a620d847f08a60fa409951a78fae12da8d2c3e902de120a8d1c6ff0f7d468603780daa33f443c06d510381b6440c0c5519d8e5e1e028cdc4ef07751ca62478728a333092435046fb8812101c28786fb07c5465e15482a701fa10828cad0670ea9464e20d8fdea3030d8c8c051918142463e385879ea31b1e7c1dd4153820a054a8c5c04300be00a28c4c5c5230f102c21951778f0a056432381b7087e11c28bac129029145b60f190ee95d30934574516b8f9a1f62867c38f031a3ea6397878e9d9702fc06c4d29a2d60eea576c1bd073d2ba61518028865f055c1974ae582c2058c014432f86b20cba560c7130e311ede3e687b694c71ff42cc49cb8d661aec34e47f98e161fe2478c6010d9d19662c584068b7b16f436743318b1609ea108c33115da19641088725816a23c2198c33115ca272c7d48a630cb202d43928ac103ce433c24f8d289567026c895433181362b944e58fa914c61964108833115821c9457688f1894215ec0d2827320fe1a7a392c2110e4a3e944788ab306a6461c8774adf8f1e23d63ef84b891e305948bb47258422121c1fb90ef04de0d4c1238ab28663026c57486e113963ea45318659042223d447881e706e20e7c57686b522fe433c55990c90c921f5c3ec87dd0ef21f2c3fd8803093e068c0d28fa502a2059c3508adf047a11c423983310b5e020476585990cf2165c2bf85830b0213b41f086fb8df61c92765cecb0aca19cc139907f1e013ea60f08ae494c7298c57489cb0cb22b9405a917515821b8405e821122da43242438fa9230e2bb48c4905b047a15ec13751898ebe40e438a878701b64044037830503ca05328c3c1e5219d461620d84810d76114a8bac0b506e22bb40f386e10422433c8b690c8a19f08442438489219e068a8b6c5850fae1f7481c880320b6166411e856504dd44f61af86d9071d16261ac8588a1ef02f406c4acd891e287636b84b68cb32b9450e89cb03b2084457486e122ea2bb48c18ac121ee0d44559913d0cb2298c05e858522fa432424381870916036456f870d02e2120c3da916d1599460e37490d6a2eb1b840ec8211091e455425b8ac10fae40e43bc91751d960d64559917d14c6460686b917f848e1ac435a8349038a45628bec7dd10061c4c3eb9039017a16148bdd01b22f320cc11780daa2ab0d7c8aa513d8cb215ec123909304de07141fc91590d6a1a7287bc9cb15d22b9437281d921de44fc243878f0f1a1ef4401913d013643da8bbc24722b21af41a4517584220fe41fb917506b22acc1378247047a416c5315175842209bc11e905b14c6091c5598157065f192419751738db245c61c7867f22df1fec3c450a9822e42a287bd0f722b5445e88b8598a27b272c5748ae50dc22b342c180bf080e44f42cc411d816204740cf50fd8dc243f4864516d87b2101a8b5c7450f3d45a67db84b8a2cf40e438651658496158a8b1c12d060145860648408a2ab076c8aa45f58cc612120a9c15303151626324815706f2123c36b81dd094a1f5c3ec877920661fec197832d0316063433f867d1fc201fc2a385a501ca15b43f887ab0ec61cdc120829d0bea162439c515f82520bfa893c583224d457605e915b871e44e406c5159848e1a828abc1a706951cc63988830a2ab123c8775153893e10ba0afc15f08e545460de81cb028d453e0948300a29b0184813514ba1fa12da8a4c51f204d451e1de91258a5a0e5e03783d684234494108839706e61bb2892c36d072f2b9410886d115d20e5c3768691143a077489251338b06101a892d13313950e5e50e8ae504221ba4576848f072a0e5c0ee86d1069a12dc3ec87e32066))) (q (q (ReplayFast.packedGroup 6 0xe9425784ad0762410407b84250b3e133c2e885d50ce219d48228a4103da0b0439b8c6d18c6316c2a7825d1819290627783a517c22fa45eb8bdb03e61cdc2a7825d179d1ece25785110a1e300c8568cae8f5f00e4052870b231912062408bb28eaf11945e246f78de614da240ca41188e10ac2408a4500fe07c437b8cc7197e32e465083ab0a9e13bc01c83bb0f2a1e7c3d587c1171a4af463480ed0b5e105c006873708760134286904b195d1bde623842b0902291403f81f103921afc35b86c50dee32d465b8c9709de00e41dd87950f3e1f043ab84c50f5e318c2dc92bd0692098c8318be10c7a0c1411492d28f5f10ac65a83ab196e12bc0768417001a10ec65490ad17fa01441e88b868eaf1f043d583ab00fe07c45c692bd18c603b42d78417001a1cdc21d804d0a1a412c65446f78a9e2dcc64d846524de1ecc3d787570dee2f1462f92bd171b0c8c8424b738a9e13bc01c83bb0f2a3f249378c36949703d41564a458d7e12bc0e48c0f1826305460b8c1909de00e423283bb0f2a1e7c3cc8fc90f821c2c7f7926f178a29142628c0d1836104c2dc80f5055a10ec1a48c1104c642b45e7822917d9120604d848107fd2916040854507c602049324a4181360ffa240c42b188e120412c8bdd17ce2f8c5f084ef00720eec23280810f2a1e7c3e0870b178a2f5c2dc80f5055a0ccc5ed818701491206623825d0856026c35f86b7095e07040e484ad03462dcc64f8c9b192e32846418465030e290452292c30bc6285c525839f06ba12025b9c03709e20eec01b84f10f2a1e7c7e487c10e161d1466b8233045208d46448081014a2e346478c8b08ca2dca644cc8905724b4a5b9c5c5178a2dcc969cbfd18ee318c1778fac96e72f1404083df014a0f8c05084c503b202fc20c80e901d62dcc5c6c187171a050463e4b7389462dcc16e87690e694b4627e8cd6a59f48dc8c79052a59b13141f14625a1761892965c06320954b2627a83b29faf3f5c1f152c781ce111e223810aa58b12b4108845915b54b0e2568a4508b2292214bc2970e6d4b0627a8fb2a57f1fdc3ce83b68ac312b404bc0970ac20faa95ec0f5257716e415644478e3e1e6c1da44018892111c063c403080241a2061c0c3018e1bba95cc4af095a4a8295bc10b21a6175a198c0c906614ad60ee92b3a55212da958d061020d1f1e3e38796a55f039c2d190a6a55b1b8c2c181df2247448c1c852ab8dc24324954d1110b3547d632891f520154a9e0288700a54b1b8c1c55123a2461e328b7c1e30dca191c244835d242645bc33e52a381ee10925e4c5a501ca0eec3ca879f0f361d8c3918bc8a5430ec4820529f8a0e44d294ec66302e20d228b8c6d90c8e45c294dc545250b13d4942504f83d20c7c8114481890e12242408a34853f03942d282c30216413c14f524389da490a94cc51f25194a5e20b8009078d4a561698202a527195c23e529189ae08827f5c08101413f8e0b3848487c302042a283e090270b547f581811026419c7f1528f8a8e4212946c2ef04414a2617782aaa3cf1c8c08550df9fb63fea867c60923cd335e01f820298df00dc0188cd698af437c1dd4c2d8dca12da5e4c7eb053e04345dcc3590bad2ed65e98c2d055e2ee49258bc9176a0b5c6374bb9a49613f401f83bb0f3e1d1462b8bb91769315e15f8c5698d7076c8674bc985820afc5e44bc581da4a225dcc4fd007e2fbc1c1837f04060acc1148bb9064218c45e24c5789fa00fc5f7838306fe0eec3cf874504060b2c1148c57064218c4635528b8d2e0dd2944c5af08314a1e005829ea50713f401f83baa4ff151c2b848218f22208293cc4f5007a3eca91dc6df0721489e2b2826a98bb10a434c42af855e489c5e94c35a4fe1fdc2b842af85220abc27e84fb18b90abe616927b176249e430682af24760b5c7f3879b0fd617542d18c34a47748ec6295279a50649e45f7528587763fc42b6528387060dfc19052818776437c20b527f8f3a3f9a91dc381070648ea93ec01f054d3fae2d18feaa4f70e041c191baa4f3089461252778c2e175293ac5470fe549be040846507c54996052848d01e52fbe932926f046a2fbc90c8b7aa4e702041f0526fa4de310a938c50720891fe605287f901e543860fb90e0a4cb2f4c9328beea4df2fbc1c18385213149b6073810aa4d709cc134855704a549a62a7873320e5499e3a783baa46b1eac12147efa46a1fba932c1f707060e148705263a42a1d6441952618c2e084292fc4d70439487e26e85e8994b0e0c1bf921e98bb0e041c18ca52476317292ec08b04a5496e03f80a0a4b3158404b8252a4af151c39b525389da0b0c92947a78dee1e9a92ac4ab019206da929c5a5248549462d78736a49f14a40358222a49b13dc101900101e5492e27e8d29807e34a2924c0850a9e0f8a923c081014949167ed8202a48718542ea4d299a52080a157c381070604042e182aea4831d843f4523f8b4a039491f829d0e421d9291fc30f247b042c86985d4a47716e41544ab586a22ad291cc5a50bad48de03f80a4a46b1e741dd4a0f9422283c1a98a1ea467185410852318a1e014c1e3522f8c320842916c5af01da105a910d221040548ae3f58740a45305d41ba522787020e0c15482a7099e48960098204a43f487c19052238b4a1752910c7410fd6175290fc6b90d8e18d290ec0452437) (ReplayFast.packedGroup 6 0x10ec61b4bf3974e0ef45f94c338b724a2260ec5b90bd1302e12a86a097ff14245fec04904092f6e5ed8bd705a2316a5edc2bf05762f6a264c4c9082d2fee07285a51f8a494a5fac24723fd2fce29683d6948312bc5204bb985de0c825d3cc31095e42b45f84b8585a22fda57fc2ef1f5d2916167926089771434288850f183a2e1496584bb176629145f98bfd02822fd2522c52d0a1a14442878c1d170a4b2c25d8481174e302c9658bb8897714442878c1d170a12ec2868bfb15fe2e9c89a921d099e291416782d505862fd45ff8bf295ff0afc1658bf315fe2fd260ec50f0a1a14b411a8ba7183a412c6184c1d8902040c25784ad001e006410284cf0a123066212843297fb12ec29682b3056a2ff2609c01905552ffe36481d317f6321c17782ab0552006419986a104452fce2578bf297fb12045d344bb8a1e144425d8bfd14892ee65fd8aff80c24a3225dc50f0a2212ec25784ad17722ffc21585b718262bfc21280df0771305601d810a977312ec57f8bb9085a37a46094bb9881614b4218810317712fce63090ad17e52ffe2578bff215a32aa605c23317e92e162578b85215a2de25fec5c50a1e144435b86c50a5a2ff25fac4af18ea42b45fa4bfd8c6a48cc5fe4bb98902311c28685110a1e2e9c5dc8c470a1e12bc8568c3097732fec8258063045208d45bc4ba7895e318a5cbc3f307f62e5a5abc4af095a187421d8b56811b12b404683ea890312041fc83f3172d2e960f08fb88aab07c4275925689032ecc24083f30aaa2e941308bb920fe2f3a5d2cba5174e19c483f8ba8979f334c668867719252ee65dc86710cea2e9c1308c9097732e94667867304c2323a5b0c2ab0695155624083f3188e2e5c6278c3f04c2095c2758c2b181615541f88c328aab151c07980850fe21eac7e4907307c60c942328c23257230da261cb6114a912061f98265172d0fce2408ca909863204256855507d601ec1f98c47185e466c3cf870b17aa098c0528c2b030e30fa261cbb3177232a42408561188e130c5e783ed17ce2f7460d8beb0072151c03f84eb1f660eec37887950f3e0c8c3e0870b257a02945eb848d178a10ac5f1499d8ace14da261cbb909020fb4623856118d2130c6078039183213ac1dd879b0fd62674606907f1839303633885d0933b167c5b98c1520fe168c62a44c3988e130c2cf8b73194630323d9c3230de1130e6348c4709d61afc35b86c520fe1a6431a899d1972130c3d9499d8a8e07c42758aff1942329c338899d1ff932e61d2854703e232c2651c54703e213ac65183a518361ecc65f85a3196343ac1db4ca38a8e07c42758c9b15fe32841d586710b463ff2634c561188e303430a8c17193e331c60dc3a5257e49d2606d07f18a92ee66238bb909de328a5dccbb90072328a5dccc47090232a45dc8bc717d2303483f8cd2981b1e5465c8cc10756158460d81f118d212b42d187370a7e0fac00b87950f821e8402582050996412c6588c0d0876332a65cc04b16e632d6267820498d312bc288850f18d132be177821a995312042b08ca903fa026c1364cad8f3e1c2c92d4b6196c2122c5b34ca987de12025dcc3bb194512062408bb31772311c2168037185e30ec62a8ca9046a2df2654c429186e13c430a85a321ce0b340a08c2697732ee4640c039185d2ee66408c4f09022ecc6548bb924e22f725dcc429188e13b46198c3717aa02042d18263077630ac3ca879f0f361eac38587eb014a0964605907306aa2ee2654cbb319121202640cbb309023204644c42d18a93206640854518651bde37b8796990330cc2408bb3188e13ac2148487010230bc1dd929b19021e543cf87990b2601bc7e4870b1fde30dc1f083e31fd602943e1846d017e034c1eb818b077a442c3934c81810213ac1dd87950f3e1e647e4870b1fde30dc1f083e31fd602943e1846d017e07648814c738f361f248434c69996242b46024c638a22143c520cbcd215a2f7a240c481148210da609c4af0a22143c5d690ad177d30468d18406981b13142609296970f02fc0f08b83a2d2036a57fc4af0a22143c5fc90ad1929290661f8481188e1adc36286351482325c6538c9f0c2a2e0c5c38bf9181a2fe40e784af0d8a12b44c3842f2082317c181814115fe0b846394c0d88ca326c5b984cf045230425c3cca7193e185427683a9095e12b48568c950a1e30342328c9b076241045b98c5f170e167c26781f30e6e20342ea82c1182344d45ee4c0d839e12bc36284ad130e10bc8208b7309ae050417f90a4980711a423390689707311c2578b83045e2fe45c6d0ad07ad290636284810d6e18d461f8c47171a290430a8c3a9483130c5204bfd895e30048568cac971b311c5c685110a1e29125c6cc47199a1b1435b8635148218746408b8d077a2fb60a083d6971b311c5228cb307a208bc5c844c389de130c288850f148a10bc01c84af095a0ec482083bb0f361fac2e885d50ce219d45c690ad190e32c4630826305822f7a5c6cc0517ee2fcc13182c1179929162578c07215a32ca520c03909de0e9404d84af039212b45208cbb199a0eec3ca8fc9148a10bc1d8904118e207cc39b85450a9e334c60e8b8716ae450c961818704ba30aa5c3c3db169e122c08c8a3e96e712bc25692a2948b12bc25684c50b3e49bc9518cc4948300e427783bb0f2a1e6c3f5842f09de)) (q (ReplayFast.packedGroup 6 0x2afc587835514714ca636e86df16794c9e2458b38a64b107c2294afd8bda17bc57e5323942e28642448a1ea643156c12952fd89964bf298fca3d09162cea970d2e925c128be1a7835b06ba28ba986c5b926194c760fc81f504d94c6e841852107ad4bf626685909f53076c1ad92fd1f52062298cca0106be299298bd31714360d44558531786b60d3c515531586b60d74505408986960dd2043c089010e0752989c0fd066a0a9a940d11125014c4615683028b6f10c421b85b70bd14c3e1d8842ea61b4b94219530b838a0d2a984c49308f94c1e0ac81b68e63191c24681590e614c0e0b893029f83122c0ac8fc0a60b124c9035303892610828e4c1f903ee07ec8e45301841247da97fc7bd0f1d4bf60ed835b07194bee0f084b8a5f3135c26e85908e63062c398908e82630bfc17e8131204d4bde35e86c3054a4bc69788302a5eb06e41cf46238da6188a979c1c30ae5188e0ee8622a5e3070c1a552ef893e0692976c1f703f60bf2311c361091e173431184b4a5d7146429e519d9abe0d640ab919ca5d30ec41d6844ea5cf177427352e583f60ec42e184e6a5c70afc92552e1826611525f0c49d17c1107620e8fdea30f040c8c352df8622484a96ec167033d4b6e06781d4a5b307744d252d78932120a96ac12b239d188e3ed87d910361fec31186a7211d4b4e32381590cfa1cc40c542eba1f60baa6f8c4a71be14b2e36e84b8a58704d418152bf8dba1734341c48f159a0d8434151f58a6a31f2860c6b50d8618d26f8c37b23e9358686084b698fb31f46b08e2505860b5c6f852a383860c0a80bc6e5202e1f3a94dc7fb10314a5e37084b8a5031b842594d6198fa358293bc7ab19a149d67db80d4a4df03f48f9526983b60d7c41252658f9a1e22931c49f2285498616b924a831f123c5669035031d1ca636b872880cf42b40338286a4af127c1ff525580d20882928c74d060548fe24c8698a40305c41a551f980d6409a8ccc069233147ce19a82aca3cb124c20d842ea3c70a4c65c51d58da6173431151b9858636e28d1c5c921d5414e7f89052a3330bd4110518d80664b02053c1e3014d45a63ca87a1078d45762a392c0a27b127c21b4adf86ce0ab2053c6e515be1f3a051c6250971000605380010145442e85d84b8a207206c40050fd80160292046c0e50119304e1778c13251943de35e86b50aed437e01b90dea1df0ea493450ed859e48fa873d20f2331418e25491d4a09f13b493b4c0d89e63032409c4f31025412e24491e4a0831614931411d8376047280cc1df22b91ca61ab8728907f486441f4c7583ba31d25f9c1e117e5132624584c89f8b13bc7014bfb85862fea7dcc03907753ece27a80f29e5b0df492a4577893a15da6f7c1df21ed36ce0f090ee9b270df480c4c6f807e31ba6afc3592401335e0ed913c959b077456643b7874a0eda40ac1f1102920160f688048f9f1b943e7493382061202444ccd7111224cc1a888a491130d4c1af888899af24744af83591119334e277881c99a301fc2a38240999f13e41dd4ccb8c1246e2663c5190a361b3a65fc48f21f932ee0f391f8997317bc1754cab848e4a72654c08b010e1a82651c4b723861022650c1c30376067a647d1ed190308dc8f94405817e101263fcc7f1b220ae46af4c7f85a20aec6f74c7d98fa3cb416b8d9298fb0b0415f8db298f741fc8228503194931e65f7822716f531de2de82ac98eb122c25a44bb88b212ea634ca91017a27da62dc34f06a2286262cc34f06a22852627c29305b92fce05e91d7219120de372883697cf02fc2c1840897c31ad435e869897b31b9c31a4b9b8dd6413a5cbc583255513260ac84c8972b07740c5453f83c247ea264c1dd031912ee36e91e2853b1f8c3c89010811b169414e400985ae0b0c5eb4007974e0e9c25d852d185e13bc00483f309022ecc5cb842b000e13245d18be5199632f463381ed007e16bc876853f0a8a023465b44c9800e14b40048bb3085612041f98c2f09de2e9c2648b99173e2e542d780ed087600fc94044c9800e14b40048bb308562e9c5cb8481185e13bc1d383bd09760f5c1f884c903da00fc1dd8795028208cc63c8c7718b231fc2a2925089930e9c5eb8be317d22f840f9843b0b5e03b42a284c896df10ec916461b8d7e07241a3825b0695001e2968009176612041f98bf11f5a0bbc003861a96af13442f4461b972a08cc5cd4007974e30bc296800909022e5c5d98bf11f5a0bbc215861b09de12ec1f88b5717b231e463f8c77007e10ec2a283bb0f2a1e847e483c7000e0f8c232842d18f92d5e5d3852d001212045d9842b17e23eb417783f10c361b1435b863d04662f8c5f08b5708ca10b45f3461b97ca08cc63d400980122fcc61784ef0c36319c07283b9057e1aae90e8be48c372fc45f98061185e13bc01e83bb0f2a1eac25692b90b72487465e8be501ce07b41dc82cb05a231ec64682ef251a086c15582a909aa09d400f833307d6305c40a8cb680af11c435586fc80ab0c640a44009985e2e9c277803d07761e6c3e4879f0e461e543e087a10976128c62d8487084e313c1e3845d08b6002402b80550c36041c0ee84b70fae30dc20a815916de1bf2627cc5b084e313c5d34c5b8206316c21884af095a318e2db842498b72fcc61784ef01be009c1dc921d020612bc2568bd5057e10c48208c22989f) (ReplayFast.packedGroup 6 0x45061a89140a7df055c1ac818ca79f1bac9e7516b83ba122c82a916b08e14c1683785e8941f283c517933d144d23c625788f0a52b106c982523d8b46039c91e416b82d6108c23f41ab89f64a5207bc4fd1f71037602180f681af035c0d580dca7db06fc0e681468b97172c2b4867898d71b640ac848d18d54fae05f915aa33f02fc8cf8be6a7d30dbc9e053e785863792888d11121914f961ab815aa7c70c5c80853e1841202f42c2883322ce036a9efc225044e33a29b4d3691c614f7635e86c90d6a331c80f53db8dc24aa49d553d989aa13741568130a7af1b0c2918300a7ab07e40fa82709f4313d427784f91f4138962778e24a7471354266853ca7231364268853c9a43136c269853c989f07e49d148179fbe3ec23bbc31306ba173416e476795ca067238ec0350302029237ad3911a160614690467b80720ed22c9c1f100fe1bba195d19110390ba621d92308363001c1148c46835b00fc01e8d5282b70c2c14985ef0c921b4c2e681ad0ece205c4138c4f05b6188433d803b09d60ba43be8d5f065a0cac0d8815b0a8e1ddc2c981070dea1c72174c5cd0c921b4c149830b035a17bc40b86210ece0b6c87d822905d106b63b68779035946d624781dd236940569d59015269d4b9e2f292e6a7a70e142c786cea79b12648d2416f82de4f329e8c1e5028d4f3e18f839a9043208431053cd82d600a29e5c4a5095612a48f28b48a793124c217530987ce4c222fac1710be94f1e24a92928cb7196c32f84e6a78b0b4c92553c38956129c2528b4aa09f0b3c82740f781ee00a2041c7ab0106090c0ad86eea73712849cd53c18dd20e6a9dfc54507c515ae33984f30ad54ef689a84cb22991cce0f88732a02f078c80b53bb8c0a11529dcc5bd0551488627d92208b7f16fc2dd86ce88af180436785bf08ad4ede0729245857e49129dac51f04414a6e94d908e8b6716d42d986cea21b032488653b38b16082441953b18bf617e427353af8b061662901c1df24054eb618e914ea407480c06d46538a72194a9d5c6e125f5194e29d8652a7531b9c34c53a78a6a1b6c05e901b0eb2364a30fc6db25f61f6c3ee881b1006187c356859aa74b17f422a5387a70e395672a8233045a36da0b1d075033d044608b8111070a43340ea816321514e8e0fb828ea743077c9b7539f875e0ffa631c43718c610c29cec1df071d4906255837d0b16490413e5139a40603620a2c129028903560ef80d522720e32881d1030b354e6e1b9857b0d3d494624e869e826b04d46658fdf23d249429ccc6b10d7618d29cbc5e317b14e560948302821f1ef43af4007800e311a084c10f000604229c9c4ff09aa154c824853ca56b1b8495a53918306061c6bb4521875a14829c7ca3116160d64595538d8502148a9c5c6e10dae2d129b1ca371682123459a535796ba2d9c2468a4ca6ab00bc1dd4813806a204a9a4c4fd26c54ca62b29356a6371b6c99451618b1645828fcc033199d47a629491f89807129c6014401895610028bbc4a722ed30462558c10a353415c8d45083a692420a7a3d3492635399e9aa92969cab38fc1128de09bf33d1c72a8df89c4347a46ee4dbf9c4208cc1168dbe9c4338841128e668a43148427353899fe20eca656c039195a0eea9c3cebf1ba208a471853858c2e186430e8f049ed743e43c54e5d8276075228cc5190b2138067b58e5d0452380277bcddd1dee08a471d522ba4561762291c0610a454e0e04a847902e53dce7b98e610452381a88fc4f9007a447a9c0cd2b0452346a9bfcecd26fb374c1148e32a6f72ca432c8a7a8e67153c3998814a2271b848898598a6db4db49a7537999d23afc1178e309d0b15142a38e84a6ef140c975537599a23a029b9cf0326e333e411a8de2a1bf039486f536fa27e4db688d934ca6d700e481f511fa23e0eea712c4f91c494da61188cdea6cf492c67647538fd61d4a9b2c4fb1e0d4d8e27a84ef1c454d8627884f709fa3e32291c523204d4256019903ea027404c27d84fd1dbd33fe72f8cf719fe336a72fce5f212a36da72fc235044e38fa702ccf70466336a67fc2350452337a670ce0519fe33741148ce09c0b397c702822f1b79397e11382351cbd4d7e6798e3b044e37729a9ccf31dee08bc71d52b39db6492c6f04e2b86a24d4a6e6c6e1256536d66e6822f046a36d26e6cdcd044e38aa9aec5451ced4d6e7da814ca6b300f481f535789ea410a9aac6e125514d4e0ab8c6aa6a305642458b94a69f1b8c1c8534d8dc61662888d1110b2d185e75d8ef70c2e3bea88bc6e1222d4d2e0f186e50972405489b5349875a0f5a9a3c10108654d163238159091a11c23b8cacd0ee20cba58fcb1f06a60d7c5164b1f94ae0d4458f53438a421642885c6dd08b2442c25d53218386072c04c8fb499731b2c364855b04a64c8404781d48eef0de42f7830b05261fa43bb8783035b32e40d6832ca683059c8a150f3a1e6423a99fc1f903ea09a23f3c9ed06c227023bdc2930fce1dec6af533986ba4ce299bc3730d7a1ad42509336a67b0d541ab8a3c946b122451a533b83c612e299cc357161d4cde2bd869ca4eb49d425b40a38dba17b422c80a2a66b4cd41ae835f13454cd64d8835b139930662498c18a66703dc21753318e9a4af4218532f93fe123c4d7477f90061dfa996c24d01314c860499320a65716e41555317a62e)))) (q (q (q (ReplayFast.packedGroup 6 0x12dc25981a9127b10f42384435924e236444783b10b8a046421a492f8dae12941d88739104e19e42e2842e924f50e446cc8d91299248e1d783b10c9250c246cc91f11b22574369943702b622cc1be83af076212940ee848f120612d43eb87df0fca4844a18491f82b622cc2c28954920711648ec894091b3247c0ad88b306fa253425286d703ba123c974894111b225140ac8647120645dc49e858b0fca10f42228fd908e1240e974894102b622cc1be8fc10242240c2ff90cb2759247e0ad88b3017a217a46cc94d075e0ec42fa891f0e522362467d43b287a229a312c4d109c60cbe2f490b282b744aca1f815b065e127c31247e986ca3eaa312c88309c60b7c01382ab003a134426c8015040a08841848625270e38c46e883d527bd189645084d1002a08144418b9b11464e44312853519fe460c34b814118f9189645388a11106138c26888a3272217a429a85cd1e09161e36d853e865f056c895832f287d14fe05f85830a6a441a197c625090e0cbc29f908d06da161a37fc2f70441161e0f384e3004e46041cf82ad0b0e1bac3f486ff0632244a3f4c319121d1bfe86487d90ff60c6448d88ff122e19241ab908e8b0f0a6c467453f89c6009c4439181055a0a6a197c6e906e2221c0f4942482b744aca1f8fe3230218940ad80bf12e6248c5cd832f11ba4f944b7415ba3021894243815b065f121c271802717360ab414d89171236233c47f86d30b9a19241ac867d105e1f7c249890b0a7e243a14dc1e9063204a4a0b82fe82b70a6c8c083af07620dec0ad815102b2055c4938935124612145cd864111a624c41b086d30bde423c41387390b0624ba14dc3ad076212a425591a112c5056e8c081d90dfe1f8c5cd829b023e0484197902517360d642c3815b159a239a2c3cacd131d0cbe1d683b108a2249214dc4e309a217a41bd86fd036e1c9c3ba8781053624d446983610316040c859429b853623ec4cf830b23c50a6e418837b04ea0e8c324835927de0cbc6af82930536237410886d30bde19fc7f087e90b0e3f4a37fc37b2302076437f8121204a2e6c8ec88df124a4f944bd5025a3b225f27f1c49d287d1896437862510e5219e08184328c4b18945cd88768c4b121c312884910c6160c29a92b48c4b218c2558487075e0ec4312885506f6219c43b86dd0bde21cc2c190250fae1ce43208fe310d6191c250887aa04b1b742598459288d219e3758cba8c4b079c312902510ed189642883ad0762433c43385ed08b21b7418a88730a6a18942595447a3b2219aa22d445131e1b844ca54458db61b744c654438762510608c8430851f3e94147543fa2562e6ca1f930ea87b50f44c9543f89c61344a0385e8a87b122c4c44f019d523c041608ddea5270ebc1d89292a5eb160c88b4589959a1ca42c443678dd20d9c97a909ca87750ec246848f130150ee44e8489113150e624f888e902312744b047b7a2661edc40852e98bfa4ba2a1bc3ad076217bc2f68903219e2502a1ad167128950be24e83fea3b30eb41d891a18256114233fc3590cfd44ae42f942f12c2255449e80bf04ea0eb44a681e1225625148fd84890fba2e5c38991a0a25707842c183af286a459c44791d9091e026c8959112a86b0ec41d785f5123e19240f086d50b0612ac1d18487093612dc8898b97111e1f5c3ec85690a6247641ac877124221fec7e985a120f950bea17895510be24f41d6894d07ae14b49c88b97090e50caa17c95510be24f42c180bf00de50bc4b0894d03c21b8406d87130e2a1f7440390c90b36121c29a895d2867178c98753c7875e0ec49e3542f80de255449e942f129950c648f86470bea2512a17c0bf03c2036c38987dd219214fc5668487128a459c447542d816a0ffa8b3c16720ad436e765916706613eae7d590daa8574aec3a680fd0ae550a618d85ff05fe06ec8125175863a45d2a13c49b033d477e0f291de956b0d7c5074a2f941e28bc55a54258632408a96ec1e525b9358e6b182d31b29358ea128d63057a354aa12c2bb05aa37ca92cd25907fd43a61b490e8a8470c6485e532d82da4cb2a10c1dd09163582a0fc48f03ba452aa0ec09507d546a624991a88aa715442a986cea5b7021c96d5403a8060e7aa0dc6b5051150662bc857509cd505e3599022a82b422427385570d4148162ff9204a43f133490f541387ea10c2a08c0ad04d9503e24c8572a7f704bc9fd540d8d861ad431e4e0fa6c217869a48e0f09d638322edc5db0bc2139a846c36d21194c96097932496334f9458c411183ca04440a4540b870a032c04a81d4a8130d84589540786de460a8c8c3b700724642a02c49d086d10761d683c9083a139aa01c1bd0519500621c84169833306421b408b84e6022c13553ff84ea47a2943c03d01ca111a192c325250e090a8aec67322b94ff609593fb8bfa114a9fcc15922d54fde0ee848b096d2a761878a9ca597078496553f5825249526facdf502114b0e30492c2a7e33abc15f8d86828b07a40a2441180a60eac3d086ef082248c240bc81721593c6e110909900ca1a82077c0ef0e6936862d192209b170b0416982d71b1536566ca82bf05a23c6a6cacda105723652983c0bf03b60ddc255934f255a1e3c98393f0a7e717fc9d653f18f1a200c3c787bd0e2a1b8c0ef93af0b0602fc275840701b2151404e85711f7a4efa7e5cfcb20b5) (ReplayFast.packedGroup 6 0x138c01382ad06660c8c1d688ef085a214448188ab12ba258c4208d350596343a4b1c3ad075e36a41658f3892bb3a0c1658d6c91570eb479982cb1b4521461d8843b10a222ac1d783b1059634446d28dab108235ba477c4e3004e0ab41998323075e0ec4477895d08763e746a58e1d1d2a21047c2495d875a0ebc7ca8d491efa385c4208e9291df0eb41d788ef120613ec1668f391a6a3a0c79980811f72153c91a879492070eb46eb48ef876210ec42882cd1157382c68c8dcb0de20fdc70d4851875e0ec479e8df71a6e3a1c79a88418102153c121874f2505031602d83ad076203144288681085a173c16688408b9f0eb41d88f2708763c92062c49d00b625ec062842d212e241c1d683b112fa2e6c0d483071e2a3c2c6988f0d1e1e173c6398fb8818b42cc34b897d0b8a0312428c3ad0762091434082cb10833c3421d8f0e8d030eb41d88ded087637aa122c3ad0762363c21d8d8c835b127c44a40c5893e124c44a8977236625d202dc48700b6066c062815da3b2237a062c34d09c6009c1d783b1018a220c15685f511c606b40ac84a902060eb41d8885103b2240c0c5872700ae1bf421f815d1ef106b61bb837d02b622aa0aec3ad0762492c70a40578f9612a421d844300ad03161d880c502ba10ec9258dec82bb0eb49258dea818b0eb41d88f1f08763c7202dd0b309c6009c26885c50d2e10b42f481ad05560ab4199831d11f60ec41d785f511c6191c19192e911be21041a6848707460eb40ae843b087e103c477924b1a2e356c7098dc700720204378854f24da1a0438d814b27e620bc3d586ef00de081c02d80c5048923be1d683af1a8238247468f771b4600dc085919520e5057647d83b1075e17d4471864706460d34243815d1efe3a3c6a18e0b20e60d8c3d5917503521cf40eb8ffb22e5057647d8647090e0ec4477907d249620bc68c8d5d0f0a00e41da84710f3e05748f341ad9d4225740d692c71ae525761d88ea4839307243674757807e13f462b875685fb17fc17e494d8f520f824a2c16506851126224892f89a200541024927858a4b42481c0bf11b9234e55a8a2e88db2e6c0d44449925e11246ee890300de138c01383b108da199c24e8431085e040c3478695028204f481181a906d60ab4469894d1105234e4698f3705663c82469d28306221e644a28f491fde3eca236c4e309a20ec4236842f0bd20ebc1d888d3119e3bd2469c5f517360dd2236c34d1206138c26883b1092611b42f4843302060504469888311f6238c47386d726a240d463a48d389c6009c1d788d3059a0acc7958f9f1f160ab4941832306661e544938e9a91a7138c01383af12c63cdc156928306460ccc3ca87ab11a511b62498487069a138c01383af076225747c08f8308da17142168da715ae0afc1658f2112aa3cda56bc88311f6238c473846b236911b61d88f83075e3e0430689031f1610cc2d181411e6e0b3444188e311ce4884236803710a22b5c477495d9206138c01383af07624a0c92587950f562574219814118fe0ab4155832306664fcc46990cb0622056a63fc01d09b2425c1108963044a0b3473449639e220b047a5495d92061364216895d12c60acc15f8d9b0c620c746d890a5045235a24b1c90309b236441658f110c620c7479490a5045239224aec4e3004e0ebc15682ab06460ccc18e88d3059636b48398d7091a73cfc8398e8888933774271801d09a213642248f5925061e543cf87990f821d147f792d111a624bc4ae85e912c610b46cf82bf05963c5c797928d0c6238024b1c3b11ec60ebc7b080271ed21d5c4678f1712c33f9423e495d875e3d847ac86671f6615ec7b6492f8762127ca2048d39ede3d649688903059a201479781411b3d11266ee8941125e112424e82d3058a240c469842d02823d2a469c2d1058a007426884d918fe42cc6cd8c1d251a18c46b482291b61112624e8883075a0ebc1d888fb06b20d7c469815b0bea22ac471837d12ba239c4b0924b1ef611247c149618dae3f024aec0bd10a111261d683b1023e112422888de925f25046ee890300de0ebc1d8892f1106253447d835911a617d4467924b1f0d25361d793c70af6238c1ff809b10a2239c46e88ef03b2122c05f86e124e924be4a08ddd05a20ae41628903076208044978945129a10c24aac31d0555253648184e3004e0ebc1d881411e6e3c441d982ad0f3217d47f788cf28763ecc2bd8f48928b240c1d78f3f028236b24a0c49f034b02d408c81a4925f3d140a08dae87371bac1cd49278f5641ca491c4330d2e10c248fc42d07fd240e2688015075a0f5c6798903040a3772481ced70066007426c8231044e3aec71d8903251a3a9a481c3b11dda16bc76b84d92722407c3068efb058240fa46ccfff077522ce27a856d1fe22072447c6bb0d6218e242fc89319ae25ca408c6e12756160c954446588ca492233cc6bb0d3506a64a681a912c219e494989451022026c0ad89551166217c5f9848b016a223a408c94d0cf2217c0f0815b116625542c281a912c20ec49cf8565222e240c21785e312b919e640881a98352253446c888f090e1224a1a41a991b2223c24f81a90aca253436b815b11664e7c04d885f017a10d60f091d7096d06a64a686d711b2223c491815b11660df448f892722ce2514244892f286e25749748941086a19e441787df0f0a)) (q (ReplayFast.packedGroup 6 0xebc1d881df255a02fc2cd830507aa201c3fe87bd17ce44cc836844108863f3437e864108de12144c0415d8b0625a207bc52d00b60074148848701862e5c07b849f112503de24392b501ee124c4b240f78b0a121c24e897311760c2c0ad40c388b212a443b9097093a127c249885510f62124435837b0bee191c43186e10b06030a02dd1d900b5031e24f889c81871f943ef93f680b7138c268805b069a1274063897b018622540cd832e818f25dc00e805b093a2e6c0d481e312fa0d3414883b111be22ac4ba80c70b8a0adc16184332426066c3c788950e5e4d42063c97512fa45bc84b8307120d016e28b866700b625ec24f88950926031c4bb40c3892625dc061897480b7127c44a801d090e4f3c0d485170522237c02d9097120d016e36c835f075e0ec41498307124a49a42fa878f0f1225d439787fb0c8e240c161867c803b476402d81ad00b6007424f849d114d007602d801d01ee127c44e80ef08b2228a07bc487093e227422c88a3279e45b40d440efa79e06a41ae888280b7016c077801d08b218341d683b1093a264c07b8625085a239c2e68f6708763d7207bc45906c2239a077c05b23b225dc24e849312fa031e4ba80c306c2237a061c97d03ba18341d880c30866040c398815c8187138c5ab405ba3b2121c1d783b10186016c4bb897503ba17d424a892512fa19246af86d706b246743bc8103104e42cc2e2867c80b7030c00e83ad076210fc02d8223018e03bc21d8d1705a60b446a4842d1a1d03be68c82d305a2352c2168d10818f0ec4063843b1a32492c6a140c7875a35049258d1680b70eb41d783b100b6060406380ef01ee492c7bf843b1eed03de1d683af0762384c21d8e1881df0ebc1d880ef087638646d582d3085a3e72077c3ad075e384c6d482d3085a3e52063c18109c6009c1d683af0762031c21d80ef085a09146ad8da309fa34a41ad82c505560ab40d480f71b2d03be21d83ad01de38247be82d3006e3682077c08109c6009c1d68039076a1e543cf879b1f921d143f583e3097a131407785cf1c2e34a4493835b1e760aac18c81a881df40fc1b085d0818f0eb41d8831b085a031c7cb8e15278a3de2063c081030205e40ee84a90762110422180ef0dae0d84063803924960ed470e8795207e3f2496640c781020ec47058c991f0a00dc33581ab24421cf42628fc9018e0f92077c3b101de382c7c282d3006e13ec91581aa81df020425483a3076200e41da87950f363f243f583e307be12f426284c70782100c2e886ef198603ba18dc18109c6009c1d783b1048a36946ae924b06b60b1415582ad0352366407bc5f50636261a02dc3ad0762016c04080f700720ed43ca879b1f921f043f583e3277e12f426285490a9610641fb8f64883307742548487087610f420c8c8501ce03ac0c58d9d0e4e10b439c8f5d0dae174207bc3ad076203da21fc493130103de7ab843b1ea9030e06180f712d10e2e24e899281ef007406180f707160d6c46e438b890e45b2111c3ad076234ec21d8d3c81ef06a49e7896e8187476400e8487093a030c07b815b0352088c9e7897a84470e2c05f93cf03ba05644648995288a267c1be858b0c8e088c21f916a87174f3c43b430b86be1b940ee81591ac212dc08187d921661fec2e288ee81ef03dc8b6418d8dfa469a07bc35f06b623ea061c15907460eb44c78977108a264c32380c506ee076c1af805b06161cbc3c29177031606342388403006a039c6ff8f5501861e5407b430b8f1e335a111c4a7036e1cd43f287cd127903169e781a880b70eb41d783b11eb610ec7af401da3b2138c26880c50c1a007485986970bd10076062819b003a225422c889c803b016c013842d018a138c00e84d907160e1c0ad876d04460aac18581410d0237cc3b78e4a8d03138c02d80270556007426c838702b6088c06285cd0a2e1a043bbce2f0edf089c6734517893a25f2185c4e3004e0aac1d683b1061618647228f0b1a623c347878de700b2145c07b843b22d10c2e271802705563c542e7830b120d1db601384e3216a0a6a1c5c19b02060d3424381a906261b7c0ed838d0f161e3c3b5872f0eee240c3b6845912aa22ac4c440c5869a121c1d783b1018a0c143b78103033621440d4838b063a228c416878f0e5e431448189310bea261a416c7cf131d0e2e0cd88510352040c182834d090e0e2c44a81db0eda40cc3c483888edb0ebc1d890c5120624942fa8974871706a41a68487075e0ec41c591ab110e076c1c4878f0e5e431448188ff0bea242a1c5c1a9069a121c3ba876d0e5e1e1c3e78955105a240c45386d9071525561a68487092a22744c0890383b605640c5485189c6007426c838706320c7c0ad82211f5e245c46482091c5d1dbe062830509c6134485986970bd2214484b876f063e20b61a681a9115625d448591ab0eda1e1c3e789808edf016c06290b30b8a1a5c27184d10bd2214484b8305069a0c7c0d48903105a25f43b791aa905b121c8b788ef105a43ec8d589769207246c8b7890e8edf121c3b7876d0ff61e1c3e7899311df191c36c867c91570ebc1d885f5092e0dd2428d0b309c6134434b85e9004e2552062c05b069a138c01383af0762127c06282ab055a17d4428897b112a25d490285ff12fa22ac85985c5236625da455c975112a0564081842d0c721b44a10897690a3) (ReplayFast.packedGroup 6 0x1344448454b83f607dc49084d19d961c4c3c6901109a20c1485e454990b6215c1a888468a5739647a782291bf5145e18b85350539138e0fd81f906860d140e286bd189d134618684d08653235c47c835311a1088e0ef8222860f0d4c9ce418b8b064d320c4c5652639056e28b818902b64e6c43e415b82b622c40ed88c50dc622a41ad8307071a1e3c3ef88c120aa22a40c5815b11620d6c462818310964fac45b418b82b622c4454835b03b623143718307071a1e3440187870ef21e2c3b58189062622bc0ab866703163ea419682d905ba0ca4354854d09f601fc12087ab0fe249fc9a6431383f607e41b590be8317056c45888a906b6076c46286e3060e0e343c7872f218a0a4c45681fb03ee121c0c485170af604a485b83028313145c0ad88b1119614ac43e81db06be22a42a5878f0f0e1cbc3bc818b117e0c6c45783751abe062408182c309c5062e0ad88b103b6152c3c487fb0f1e1e14397878b21f60c1c1af81f702b2123432385cf211e062c23888c70586102c9f993fd115a46ac45e418982b622c41af81db02ae062404d933e860f056c45881f706260c1c46393f3115914ae05a88cb02b622c42a488af06a6212c4608db3090e12249a088be8a2f231428b852b1181173e24688ee8a57056c45888cb11520d742e281e30a5621f42a488af0c92152c3c487fb20fa121c24488bf02ce02d48a1454b82b622c41ae81fb03ee20941828307217a22b22a4c1fb03f20da44a2452b82b622c48aa88ca8a2f056c45888c51152230418885e3118e11b445b44df86e60dc60fa81f90af609aa0adc1fb03ee056ca1188ac82b72e6c45488c502b622bc46393e511960a4c1b881fb0a6a34841b78f1886e3056c45788a906aa0d5c465837110f913660a08ce082b707ec0fc815b10fa139426988a906c642fc1a18345119606e43588361073a136426f84e3063e17a2271c1fb03ea365470344df9196136443e88a906c213940fa84d303ee05049e785e91cc2381c1138d0089b322a42e6831f118d0c6e0b8831a89a323f48a0888488db14d423644c785460d2a25ec03d09f243b2237c0150bc61aec3298bd888db078c224c583053910fe27e84ef1bc1106671a8edb04523752201c1ef0a22267439b43b1807a0ec21f2cf0307c739041148de287bf17ec29543c1807a039c1d8d2b107750ebe7d38ed0875b0b0491043a38a8e46321c5c6f51b010d961ac8ac2865f07740ed81d913cd0c6e0fd81f90cc60d2a175c1db03b2216a14ec6e322450576372815c835b02fc5c141a9a7be4da20c7c5ff0601057614e933a82b70d944a24015802a1122077c0b524ad030e0f0874a804f0d64861401d87ba1bba00ad1d9002a263400a801d01de0bac4c988e7018606b444e832f0952138c01383af0762057436a815b0bea11f449582ad0c82425c48785f70ef5056e00a801d01de0bac4c986d502ba06b444e88e706c20ec421785c501860cbc25488cf13020564323907d105e209c3c2893d0e7103be00a88e7065e03bc2f68015003a0ec421785c5062a2634a22815d0a6a440c31040ef931e005619781ad003a138c26883b108b20054451842f0862040c10885e92526261c18d935120661e240778311105903be39590fb035207a40ad88c909c6009c8658023122e04a418c82fb15be426a011c309260100560d6801d09c6009c2688015075e0ec4011842f08620bac10285c50206220c45380ef031e056c0d4887f21960c7c9f9888705560c241048e571c8a39447298e4f0eae36ea0c7c3af0762078c96f83110f1645bc3b5889905ba17d4148888b212e0a4c44340ef869a03ba011c18f069a008c9e781a906b60bac47d418f831e00741d8842f0b8a10c4081838b091605645ca90330fb20bac0ee905513310e2e24581dd0dae4b4a175c01d2865063e175818f0dca11b2175c01d261d063e2f185c5065e00741d783b10862040c0c785f520ae11f41c592bd02a21904247909711f624d448d8293024217dc196830905d61df20c7c1dd003a0ebc4c488e3031e2acc341438b820617141d783b10bea415c23e92bd02a2190484b8b950e4e1cbc3bc882f0cfa23ec49a91bd12350cbe0d6801d075e0ec444a842f0862171408188df12ee077419785e312fa123c36b836125a625d42fa8925257a467484b8293120d0cbe0d6889512ee07741d8801d0862237c081842f09c613444bd85e90dba4a4c4ba81590916358418dc35b280e06a2111c58326dd06b6a21801d87f2007207bc1c302910076497801c818f1184062c7c70769016e29a8fcc80470d341af80c4803b03dc011801d075a0f5c1fb806f10de25a41c5805b018e02fc0ec81ad02b644ec66b41ad83b21b5405f815d0952230c06d870d0e2640e43da878d04f6458466b823d088206a4138921106c624aa061c37706fa056c461401d80b600741488487075a0f5c03780c303c243243ee87e30e261e4406d80bf017a22ec24e849f10be056a07bc05b09520074148898d08b2265424e849f0926425c4cc88a1130a244c0ac837b02420774566887312da23cc3eb40238a5a03dc0d688c307ee088c3fe880920721e44011886f0dc6416c9ce823d069a09c2011c1ad07ee06a401184df061709cc136836304a5088e111901a848b1b8c2cd42238daa0e2a0d6c0f700b621bc0ad86e306ee25a40ae852d0952))) (q (q (ReplayFast.packedGroup 6 0x4b5a0d5c0370355189627e8e24828b0c640a2461183be4d3a2fec6e5271517ee00a8275003643322e7c1dd1ac1152626b930c8a7f0c149c244e38dae1a0a270c1f121dd13661bd906289a30d3c99e41a9835236dc6e8822b19b50dde27284d30c6217a21b8d03910650ca604d80d885fb44dc81d827c804b0dc401242e38b0a1b8482d87590b310a3e171848f051d0b8e44b848911350a3e246897e835b24640d6888510621e4466b41ad910a23f42e7831b1211056e2b38736804b056c012933f035a02d444441ad83ea07dc7198dd326fe089c1ea8cea8343059c24b91428313079408c81a082b706240ad891903f607e41a18165114a006c104802512be07dc719835b11f106260fd81f9068605940128189035a22341ae8880835b006c01281fb03f20d0c0b2818902b606b4104831b03ea0d7c1b08943091a0a3c13481f705c60ff471e42e3864607d40fb81f91b8238b473583f51cca41cc3d5873d25a2398a147c1f903ea489a0d6c90106be22120c4c0250036062410481ac831307ec0fc834302ca0d14320815b063607d44808909110a076c2468188835b07dc0fa8dbd03f6391c0ad8025035a0c2416082bf1c9a39846b383210c6213620c4cc6b031245ca0d6c1f703ea36f49258e5a82b707ec0fb81f9068a0d0c35d92a2804b056c27084d309b600920c4c565013609c20add3cf0312348426984e50bd207ec0fa81ad1e12056c0a0899b23ea265a0d6c1ad1099056e00d81fb03ea07dc78481411ac63dcc2e68d8b02b624520d6c01b11d608449d388cc831307ec0fb942282b708246de4025a79e14f2010c22719d5006e00d815b241e1af40fc81f7050e0714012894903120fc41fc848312fe07ec1a589290d864724486802106de0db44c8889b11ca12341498ea88313006c0fd81f903ee056c14381c5241e1af41a589290d8647244868025129200844c5896706de0db498e8991113623942b286d505264ebc3bf8d5e804b009400d896710da077c4c5858327d64dbc053c09b0311009600d815b069a138c494832912920d4c1a88991051e226a00dc01b004a0b8c17e80a70a5a4d2c00d885b127220444a840a783ea07dc67f801b004a0b8c17e81f503ee01bc6df80a710b624e40f081ad0dc2254217ec1f503ee0bf41ea831f1b7e37e217eccf303ea37740fb82271c750b8e0ad834d0042009400d83770dca4cec3f1879103f607dc808830506220bf4171437782b60d34271801b094a216c49c891d03c202fc1bc89510dc24eac3eb87dd0f6a1c4c4018376880f14d42cd4025803607d40fb8d211ded006e00d80250653056c1a6802183ee07e490782870d6a2bb200dc0250036056c1a684e3262e056c1a684e3051e008499c8996864f07ec0fb90bc85c70c34466401b82b600941a684e30036216c2a4832910ad006e012801b05c6160c19342e382b60d34271892105c60ca61a78020864f07840ad834d09c607d40fc82e3016a008413883110aca4db2171c34d111213442bd809b27a900860ad834d09c60a3c194401b8dc2056c1a684e3127224742fd801b077a0f445f387bf0f6a1c5c3fe8ecb275e026c2b280208037160c0f086e1003625641cb853e80370de405f81e1094a006c0fb84db27e6152c480893f024217dc841806f203a1c3437e83270e71009625281f705c6101c0f08025127202fc4a886e10b0617ec270806f07a214fc80e89590e1a1c4c9f9854b0f6a1f74480893f226643241bd81210bee0f6424386fd0e72300c0a886410906250a2fdc9510b061b8405f81e1094a07dc2968d21079e16b45cb859b27e6026c24387fd12020dec2a5893f02421bf40a8817b228622322a5c12b274913860fa81f719fd008649c85830dc202fc0f0801b0042138426d908307ae04ac1de902d194614d4243895907fe17f48e783ea804b056c012862502b607dc0fc82870bf632ec0de889f073e0dbc4cb872911d500960ad840703c200940fa81f703f21b842a5809b07f20fc4308920f050e1b0c2be86bd016e071406c84830e2a201c2cd852d19fe0f440a091b718c5152e20386e102b607840fa81f703f2184498e920f050e15942be80b70b32201c38a80db0a96397a312c1f703f2506a308c15b03ee07e490782870d6a06f481145ad8dc2160c8828eca880f0b8c42d815b03ee07e48c0920f050e215c35a81bd073e32ec1b7884710f21ca4426437781b607ec0fa81f703f2160c5f393af226644b42cd83a70a5a13ac298822f1b6a36e439985a90b5a1ce2171c6e503c6056c0fb81f9241e0a1c361857d0d7a02dc0e281cb239244dc3c7878d0e2a200c17180db00de0ddc4b58911061a18921bbc1f503ee166c2968cfe85c7056c90786c3239207e40fb8287038a02dc35e857d10c221c442981fb03f20d2c42b81e306ee21e41718847080e02d498e44078aca0fdc1f7904b090621a21bbc1fb03f20d2c42b83770dc244dc3c787870f1a1ef440184070b360f6430892d710d1184629684a50ca21ce42f58611272e21d2250c48b22d90b8e32481e306f612940ab8acd091e1f5c80b87790dfa0b8c196428f83ee07e42509337016a0a3a312c6e506ee1f3c80b878f090e1ef42048407077a0f6422a848312f2260c2fb8121180517ee0fd81f703f2483c14386bd261624b22fac0bf2405152e18f8d2089a307ec0fb854b06a2) (ReplayFast.packedGroup 6 0x1b842cd411f891a2112053ccdb238e339a041c025069a006c2d08585014e091405e808d051e020a046c1e1017a1b842c287bf0f6a1d8438b87fd22f5020e2d082eb048a0b8c05381e100361b842528585224e2f9c0bd80832226445c2338469064d020e00d83a707b60f741d480bd03d60234864883b17e62e5c3eb802d00a613ac28787cb0ae23ff43f8864b01061044238408d88ce11a40f0801b017a1b84046917d252d02361de86e1094a006c2c2837d03f607dc046859b1f9a201c3fe85eb08823cb481c811f05ce09f21d3c3dd03c202f4370858520b6436c3af90390fbe1c543fe93f701b648542cd802d09d61fe2193c3bd003616141be81fb03ee41042cc8a63100e17ac2208f2d023e0b9e173830308aa24120bdc2450b420bac053817b0036161437086a485c70b8c012417b803600940bd82e392e20dbc49c417b83c202f438a80d901b61b843ef84b7275612941be912717ce02041938443036e05ec24887d11f924efc92482e2864f02f42c283270ffa40e482d827d24921e8c80243278b0a48542cd93bf0f4648c2122c2eb004a21e4122836f10b50bf620d8450848b0bac43c8861014e006c2d08585004a0d348b6913703c64dbc3c787870f1a1ef481c88030cb20cc412284eb09be211c24592491f923f0a175c5a1014e1b84252801b0b0a00941a6837d05d6218417e916d269644dc0f1936f091219b43c7878710d21ce43de85eb22c20ef422091e110c90bf642d83a7108e1e24426872910ad0bae2d080a70dc2006c2c281e105fa13842cc91170ffa40e4175801b12720c9c9d9890089c3138400d81e10dc245f456644e18036161405e86e109c2162c352c6a5011b14b4046458b8ace07843ef87150f7a47ec06d80d9005a449c0408fd689c30094448836d12710c6e2c281e1017a1e3c3c38715207245e217ec01b06361682147d13705fa1e3c3c6871510061f541178244814f006c2d08585004a0d3443680bd051e029c4a4428f851e00941b6889a874f0db4012428f90da0094147836f0b42252400d831b817a1614012834d014d0a3e175828e8627361c6b982c11aa10bae5cd8d2101190a3e147817506ea0092053d3a1014e456a147c28f06262642147c28f109a0a3c3338175004a0d8c2c588da851f168436a831b0646006c2c28025069a0df41b182eb051e2184434885b095603240ac8647091a45c41c787b70ad21e3c3c387850f7a40e439c88f722c20cc428a84e0851f0c6c0ba828f06460e9c4a444e18b4e13821d3c01b017a1b542c28025069a07ac9d0915b273a159c04e809f0f1e1e1c39787150f7a40e40a987d520b609f402890850eaa1be41d38be710851e2618d886909160564012834d06c60c4c42d8879109a1b9480b91b3059e5082193c1f703f64b0c49f832708b20c744ac45a190e2168444f80250f120db44a847899316137c4cb86d7004a0d3400d916d2032122404d81a11305168600d8871131625ac012834d0b42265c3c489510dca44dc8b690190f1e121c04d87bd0af644bc32c478986de00922d0c025069a123c8b6895106c623ac394892c8b17006c2c584ab1102076447c8025069a0df41ba88d706460c6c36c8cd711c21e3c3c387890c8e12348b887850f7a40e439c87fb0cfa13cc8849161066214542d084e0884713940a3411588460454218485f8a7614e41bb4855893e214e408819e90a30794855819c9097081c851851f000d0e861a581d504fe0e82424c41b239e1254979484582b223dc9329268907707845524601889e332c30082aa867b0cf41ba46378d861ad431b41118a12489495d4015802a0442418c0152829176e00a85da905b0054a0c4827802a46b206ec01501b9209600a92e68cb7005432d416f802a05ba3b3c0150ecd0a6600a8298902300545724653802a194a3e7c01527611f3600a91628eff00549ad477d802a4c823bdc01515d11dbe00a920c8edb00548734765802a41423acc01521511d2e00a91d08e7b00548074735802a422208ec01502391c0600a918a8d2b005441d44e7802a4132096c0150259139600a8fb4826700540994029802a00a21bbc01509cd06b61ab900a811b02340fa81f719fe4e1c0d6814106ed06b60fa81f719fe4e1c0a08d64811b07d40fb8ef709ca06b400d81fb0d2a0824380803b04523aac782808d09f61d943ce83bb1db51c060fd81f51bc2373c5fd8de48d2b07ec0fa81f71b6e38fc7178e43007618541d644e5820606b40fd81f50e0231f411483e5a7ce373a0d6c1f503ee33fc9c3802503f206b434a814107ca37146f18d510a8e199c0fa81f724f210621f2c1f503ee4e1c67f8141004a06b434a81fb07ca13dc39a8e2f09ca359239ac1f503ee4e1c67f814103f608a41bb8eab09cb00ec9db43779aa208a46c141ad89a613942f481f503ee0ddc67f83050b8a006c18e8b9b02821cd410481ad119a2464480890d22de242424b80b525b91cd60fd81f503ee38bc6db8e3f1aca039401d84f1248906b64808025069a0dd419181ac875b16941d6470183f607d40fb87011b860afc725470183f607d40fb82d72371072627a8700838f071c0e44549899e1522183c6d9060d11b618b846c848b16141224731870e234a395c6cb27b91c9e32b923e8deb078c80a468380de323a263c169098d1a06372933a8cd731e45e946518cae)) (q (ReplayFast.packedGroup 6 0x66e85c8302831b13e442240eb8012186a074c84d0e59002625684af073a308c9508009109a192c2194075846a311a029cc5f25322fe2004c7d50cea0024325886301d2014c5f58be317ba2ddc27c803307761e543cf879b0f421f0438187c90ff20632029cc2f039e07040a381030c961a4c1a6839d058a00fc27e83bb0f2a1e6c3d087c900ea331416e8b9108760ba4843876900a6116c36e8819078e1454310407589fa00fc0e781c1028e0eec3ca87a10d26211c36481d300ea203417791bb1f5e0ccc26b86a1043901d627e803f07761e6c3e4879f0e061a4c2348c3f0336040c0298075046a03ac8438c3681d7171c3098c370f361f243ca87c10f421a4c1a68469095e10ec1e184170826116c0758b972842290a074c67510c60ef43ea80090c960e742518c7117ae2dc4632885718be162c2d1803100a647e43ca879f0f361e843e087030f920f1c1e18417082601d4843845b0a26145405f80e901d607843098c1108d641a2431c67517aa2df41138ba690c32e3c1138c048fab19d45f287d51786327c5c58031073a319c3498847095a47c43ca87ab044e08d46008c4705de4a648dd8faf2132005c19984dd04ea305c1f58815196d19d642381411766192c33a47d58c96333416b8be48ceb040c00484328c971a4c4238469187e1a5c4308411188e001c33a88470d2611a461f869710c21044325469390c61a4c62380070faa19d2349c7d50d2621a45f2469390ca218c2348c3f108e1f544368bdb08221a4c43583d3001221bc01d82d11916321c64187f909fa2362437cbe317be2fa45ee87f909ea00f446c4865908e21ac3ea886d17b621945c28bcc90db218c2348c3f085a21ac1e988470faa00241ce8bab17862efc5e08bb7177a00fc27e83bb0f2a1e843fc8865175921ae4318469187e073c0e0842d028d21a64318469187e10b464682d11785218e4318c5490cb018494c486398560b4c3ea8bd4831b2db42d18469094629044328053210e105c1e1845b00ea184c07480eb017e07840c6400988d230fc205842708520022430c39d1845212e16f82a88fab212c3ea8c550c974874003864b188d1f5642687d49097212c16a8c2a909721345d94847858a309a366c469187e10b45d9439d873a0afc5ea839d05861b3490e8c548d9b0e743668c47108e192c003484785863152366c1030d9a1f5688c872d839e07040a346cd857e2f521cecbb3073a1b343ea439d873a1b361608469191230fa1cec93317a90b162348c3f0e5a0b141ce850322321b3436486bf03a61adc5be842d17660b1c61588611096211a430c22b17e1216e2818bfc8e5b0b141ce8503208a1cb4162839d2232216c1158b9090b70b141ce8503040a012400983050d8a073c396820706020b3c15b82c9177a2edc5c98bbb054e09541318323175e1bc45e3472d858a0e7439682cf0592437428186c903a62eb45dd851f108f095410286a1001e409a396c2c5073a140c36481d3180e437428f8bcb040a0b1c0078c931816409a1cec305039e0b1449981c102910b1618281cf0382052442d83050d6e070481182c5069a2184431830506220c5436286b70c7204640378103095a28ec5948b39167e07749a8872d0e2640744f542c58d8a0c1435b8469187e218431c884708520c5418881cf095e07041ce8af316620c041038865059a0b14649486597c610ec5204863860a1e9a430c86117d60b3c5d5486185960b345e5485b88d210b461f4847999a0b345f247d18c7e0882287cabb157a1224561446988d2311c3e882330a1d211616190e2874f0e9c2478489142d1f5686e8bd4888f00f4223446988d2073c0e083d502991e9e0e781c10299143e2348c2689bf10ec3fc87a7245911a626f884509be121c21b8469095e42b45f684cf2172167c28787d5108e18341ea8c6f0c37315481f8c2e8a1f121c21b81190faa137c25790ad090e10dc5f68469099e10bc95c86bf0d6e12b41fd90b90c361a6418f83750a1e2b9c570848b143d1f564238487085e4ae40fe87d490af2e441608b7e8a1f121c2878bce909b43744994847908e121c21b8469099e41145ea484789be211610380070a0218c485c4761807a37d226fc4df0ec1210e5fb8227170120365c58b7917121fe621d900489bf0f5426f46a5806e488226fc6a509bd1f5662a8bd50582308a26fcbf117aa089c5be4009895a12bc00492a109be2f022b0cc970ac2303a3e8c6a517a91e262d185a50f122f8a3dbc4af095a31b49508cc08f47175c26287c28f134ae45eb47618d4a2fc433a8c4689c31384611472f936226a424489aa8d4b1a9486e8503090e12bc25682050026318a352c933090e12bc256843718c61424912467584522f52325c22f16f918067e492488b4301dc0144599986e10ec618458b98ca10ec630450f8ce219d4648405b8bda1b6c02d44e1a54230da26fccc505ae2f8a004c00917962eac1608bb68013002463882bf17d511a621b8b73085d119e39a88268883024c0a18e5c864b169427986730a8e175c40687ab0ec60c92097c601025e1142208c5010c6230721d3ca19091a2b6a18dc78d10061b542c2831b0b350df60a8864106950c9e16b8d8885d7344c68e82c11a5d0b9e76f82c11d410b8e7618dd105823a7213ec09b2031091605a926281ef07948a1811901ed07ae0f080d882f7) (ReplayFast.packedGroup 6 0x84719439d83ee1aec421839c918b0cdc15448c39aa208a46b2442188420dda45fc8bf1ba5230619b84ac917f492c76248bd9bba492c76b48bb9ba2492c75948b786220c5c10848b18cae03a234ec6bd0d3922be81c910c915b08cc11b8cdc8adb13d49c4856c87872fbc1e148ab9c9e08bc67e40c9819249023f7c6d721fd14de27787ef0a6d082e10586ee91531b7c715405380a647b222bc45727760dda37bc4ef0dee0eca453c03d1a111d5e7598eb71d7a3a7475c87571ba122969c08d1285cf0b9c6ea48a399ea377c1138e3c91430e0402b489f829e33b244bcaf3112d22761988a0891370f2c014489989ca00a40788148912f084418b8a9c912b3b34675822f1c65224e6e98ecd046a33aa448c51b0c1522366bb82d71da1222e27784eb1db9222601e8d50910f13dc9b248859086457a441c1cb037a052232ec6610cba217a440c1a7086521fe22d901e90fb1b743698b6689fb13e427e93291c4d130e261848f0912291a43dc6c30d6a18e243cc65d069521d635d887490ef123c51a48758ac6210a439c663240121c6240906a90df2d9458c8b0090db01a410d48458d760cdc18146898d122112435c84301d121a635d833705fd21966fe8de705863552423c0cd108d218e13f830290c30f0c110412f834e04ba302c8f10c0a0dda42bc3f7086d0a6613a801b053121363738726908f1d2c0a348458d2203a2421c6070c060dda41fc68701d1206613a801b0b1e163441290c08bb71b9c13a801b0c5212bc2ed455d8aba03a2406c5e706ed1fc6314862f01d11f562ab83768f6f023c067419d83ca067237fc5270dfd1e9e07a84168f131ba4a01441d883a42b23b4c1430276021a39ec1430276015a220c08f08811cb640880568e0703d401446ab8ce219dc76843e58d560f92380c2cb059e3792367c4e51fe91b3626e82a88d93093c2b146c581ca3a9235fcec91a4e3bec77c88131dd91ade136833904e51aae16b93f08d371fc47fc4693904a002204ac095012211a2210c42107d5105e20b82aa88f711ec0e344838cb6120a33acddd1afe0afc753464b8e9a1674950463585a20b4c6c3461b81f600a20b4c16d02d200a22fcc6390bf20aaa309c3830252015a2dfc41b261116f6199874c80d301a403280568b6704042e19288821b04348308cce8b33024c02b458b9bca3c1411a8cfa87430f4422a4007800e0e82220c0070881158600393b88aa7001ca054515800e4b6a273c0070aa5138600391de802b001c00a44af800e4f4a22bc00708ad12b60038c76810f001c04344a3800e16fa240c0070b6511ae003939288d3001c7f4445b800e331a20bc0070b791056003873c81f7001c07d4413800e1c0202fc00700bd0fce0038fdc850b001c14243c3800e428a1cec007107d0ba6003904885bb001c27342c5800e3f520eac0071fa107060038fce81e3001c07840e9800e1b3a02bc00703a9014e6408e04803b0794650814880131f3c31c40038016000c05040078012015c1ea8c47003a32f40299187000e08a4355405388d230fc1f983f9174500760048469187e10a45e1801d08d230fc21392b9199a0634633400980ae0f542348c3f07f20704029843b08d230fc0048bb307e610a45cf4009803a0704029843b01d20b7462380091f8a1e6c3f582c5073a2fac30a82e8873b00747e2879f0e8a00247fd8c55003a07047e2879b0fd6014c21d8469187e494c1fb87b685bb311c2348c3f084e001c1148be281d3311c0e080530876007402b84811f8a1e7c391921d003a120401e8c4700121adc362863501d2331495c8c7101ca042a162c469187e2e7c21392b91752494c5cc41c1858a015c1e88c47174e08a45ef8c4700ae002435b86c5243a18d49198cb280a7014c0e042c587aa015a0e7c061229106c61af901680a700242578ad31386014c56a401d993e007402b86b70d8a06c41ea86348363015c1ea81b0838300242578ac48363007465380092466311a029c05700de11a402940e98c2a0b72029c0bf107500762348c3f039e07041628057243a2f740d88057193e05045de921d17ba00242348c3f084e326c0738c150e361f0401d81ed073a2e740748c97075612bc1e98c9508761054562805300390e762348c3f084e326c2168bbd01ce00d41ce83ab00ae00240e781c10292042c90e871b17ba1f040f686ef0362014e0268c9f08d230fc2138c9b00ae0f4c64a8b6f00b2014a1cec08100fe158202bcb7d00ae08c420942e98f124d62074c46907ea30fa02bcc3b16fa015c2348c3f039e0704644814680eb0564a1040578f4e073c823805701d20e741a684af001201d410881cf208e07040a381030c2642b41748469187e10a42cc42e9801211a425784ad15a22b4c50a81590b9d015e00484af038211a435b805715a620dc1cf8ab880af00243d38075258a084422c8a1902b22b2425786150b8a104c234860f0c261afc35b84a305d21a6c5738647078642b457189c70b06445405f81d91f9a1ff402b8b74882703a45ea43c3908619cc430439d97e2089c5ea42e988d20fdc61f40eb899e14f203ac60d00ea18c4174803101d50ba6074800917d61e2484a8bdc80eb03a435b86c50c6a11a461f8427188e002403a8bdd17c61b342778de881d712bc2568c5501d616942d184e085bb002410842c5885a05220e9c5a30aa9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c4134837502da27cc42285790aea21ac97b852107ad27ce8f483d682db044c08d88470bf60854309816d0e95211e14381bd0396032c42344e789ce0f5a268c4d113e5283e1bf838106c927ce1698d07044e39ba268c2d3046a08a4671436586ca283c39884d086cb1cc41b28a0e891b3eb40d384308447123c2468b5d166a2d2c11189f29487086c84c863e883b10747d8489d88b2227251fcb65169a2c0452387330193082406449a98b2e20043fe881b207226a46c98b0515f617b4467489d95b228544e18aad15aa0d6465f44b188b2290c95f8b5a81b312c42cb88070ffa1f7c38a87bd2072298c99780db01b201cc33d879f0e16299c5668a3f246e2272533cb5516124ecc54c4a6388b224fc06d80d900e219ec3ca87a1078e2f9c53f93a715ed1b5e39986d70dc22daa4b1c96301d1139e273934301d129469ca8320948f2bf458385f716b1258e1e18590825b04b418144fb8c4a13ec2788f8e8337210c0cd435792c60d5c1ae834f163527be4f7934e94834ff47ef83208c0b1acc302496392c62af251ac5350b2d28be29a901a8c0b1aec3618604945b18fc10d4a299f5e0aac0928146942f07848be49f181fe4e0a4f7d11b0b2d2766282857b07ee4c124d8c6bb0d861b1c30248a191420aaa4d4cb03152231a46c949a794362bac1ac8ab086a3277c1a889ae90a3132c26a84d7149622122ccc59910a1267e4f6848f13492676272806c9337414c2b74599815e02a4272909e811f023c2cc4999816202ac27244ad81ea12b23f3d3350fce26924cbc039132b151c9424993891a2d7a406c5df10190eb66798efb1d4e3b5c6ee8033075911566658454832f2c7c0cb4981803226024c8ceb11e6222ea4c7c119029526360958ccb277608824b7c1bd220125ae798896b12de3b424c5d36719b5262622d8376930f147c78d4985886610dc24992a093073ec41eb4981802e05cc03440c5818a11724bfcd751d663b0c0c68e9c92fb140429e497b90be0b162ad855f058925d666589748bb30cfc0b94455a4aa11522e9c2311bc512fe2ec84bf0ba525e6325842e92ef452400c93d892eb3ec492a93a492e712344f945279fbe3ec422784510a4e49524b8c2b71b9d25be1668dd292db03e4156496b9e623ac24b4c2ab034e4fea4b2d34f07224c6c5b24963955e0d4c57343458cba0d120cbc19716220d645a34357961a0d5c5a0495f899642924aec5850b06280a4aac95912aa20dc05f8ab6823f286456d8abd023e2b9a4acc95524062af441d8abe92ab270441b89c6832f2c7c51d4193832e064c02b4933886e24cc2194951807a45724a4c2d125a121d63618874928b132c87849438c9610c2490cd771da20b0c74f48dd9242354207cc0f911b9235e46b8eb0927f27644d389f10e5227ba48dc26d123609ca49ec36f04e524e693782ad067e09ba49ac59d0e99228607e80f911420aa2380c7011ba235d416b8ec2926711dc21249318e9a10ba497cd751d860b0c74e492985a224a2496c059125714441094929857e3a7a349c5390d2522c66e88d75057e3a722aec6e9116115662ac855c924f124c8e549259af63b8c16a8ec69213242401e80391a151c063808d5112470b346c3492185aa3792257c73527ad0f961f28de0850b12bc8cc8284923b1a1c9cc491b848e0dd248cc3ad1c5d22364468dd2922f376475182c11dd5245607a93469227239415649118abe156c3f8490f8452359415f8e2e87cb360c16b8f0486270f941894037807e00da435c38310d512f64878edb1e0a360c25e8eaa920f00fc48346078c0e4532487c22d1c5e38d46b284bd1c85229e01c88a6806f00dc01d8d0c81d7135c075480f8e0e203a352c6a51a2637949b58dd48d4b492c69186a51dbd243671e8efd0452377a30bcf872496387a29fc53f0c2e3afc30a8ec292171cd414649099a4600d46bc49078072344a482d1d30ed9240e29a8ebe91cf14d45164067a3d214a403348db9b06378415f8eaa906348dc05280811ced1d9e0949310864b0af419244f7810620c2012c0250ecd0e76359839c821b00f4086449789ee49fa08ac4970229209e9078826918b00e4967454989ba1522459c04b11cd21f646d8c248b83170446247338db621f232fc1dd200d16fe32f85be8787081c1e1440389d6100a195c033065518262a388b28b971b6c88a45518db6172a1d4c3a90e6504d6304813482c707940b1446b8aa211aa3bdc1fb0ef524066ba8eb31ba2498476148ff83ca42c436748fd9c823b843fc8ef091f735e46ea82bf1d4123e6047809308d123de76b8d7f1bba498477d48f39df23b5c73c86f11a4d238e74e8ec31ba20b0445d4485890a238c1ae835f143123c60128759033923be13688e504a523ae45b8a11062a28ea473ccb514952396136833304e5238e55e8361146d12165288b4106b62b9a241c4850852120a3e6d2ed0f9923861b5874d1245022612a808891bf0dac12948dd81fa015a46dcbef044a2f4a46cc01f02da2d8246bce33045a3b3222bc12b236e1b1c22b435591ae236455e83551619236662d835b155d235e51b8c5b1451234e7828de50452390a468ca9314ce2a4452f93e514dd233e36985cd0c410d961b28aa889a31344a0441338266114a466c09304a5232e21880fb18c5232665c826c8c0b181407443e582060f92463cdd30043) (ReplayFast.packedGroup 6 0x3ee2bd8131019203ec0b0850501060464089811b0aea09a42ee88250e6a08642334269a41214148e68c1d0b6a221441588970d49058607d80c9029601e403b920902621b2c282808302c215d44ec85dd104a18f439a917f0eda0d940928149037a190410b82a9050904c61fd80fb01921b2c09885dd0a0a020c13485570c5218f442f90c70d72014c03b8675270e485c84b83ef07ee250a098c505239a251460e90f5026208749c346cb81f6032490e8505208a052a352c3651d611a4e4e384591385196e163821081f715e407d83f7107903ee07d80c912d6210c4c8922f117903ee07d80c90cb64a7c86e814a8ceb23e43a5465b8c1a03ec27f85390aea0324041882d0b3e0fdc1fd842f25ca3c2435240fb81f618ea31ec7cf0d2618f2320c0831215186e358861a884b0194212455d86fe15720fdc1fb0e0518a60fc87d48c4b1b848be44838cb6120a02dc4a900b5001e1c080068c371af446046018afe160439b45a18b42293c52b8489149101b61e7806c8b43264c247848b16c511ee23d8e428b330aac15480fd2125164615e8dce8263135c30181308acb1cd43504537a3a6085436187cc82c307940b090b1015e1b3a0b0c1e50b3242c40b0852380f21682287c6b31361143602990b9035113de0f092d8858f0b1c27b44fb9d623b0c15e8e9c858f13ec6c382c71da113ee16482cf1aed13de7588ec305aa35d2273c0f9054d11ae22c846a89c70b5c66d44b19cf620d477244a3845e3592246c1811a5d11ee6b282d71b6d11ae5568c591571086610c876c88af3f1c695442584fe086a1d6c2c11d550d461a889ea819303241ea80fa866b139c19042859aee374c74f82bf117d088e19a837483a3004c0ced28909ae4a320b6c4fb0c4a38442768e0c81f7032407d842502820c7c4ec40fb81f61b2c35e86c30192020c111857b02da148c212921d0282050c03b8079236e0fdc1fd83ef10a64be4218819d04d20dd432592f111b20d2c07f8028833b020c22087b70c3505b62bc80fb0192020c39a814107ee41bc212411f810600a422089da80b301646eb40fb8af2032404182230af601bc2b2830507ee0fec1d69135084a17144ec862f0c52183409d814300ee01e418f831d10a605b424087f1105a190428683df0862123410d840b01f609d43b686a104d2037c49380b706ea0c8c08f890911b60a1447d83b5018e14dc21f87950bfa1eac0ce83b109c64fe44fa9203167506766b5908b1a15047e08f85fd12aa143c901819c82db0744507816d185110961d6885681f7486410d827f01f61db21d6c14101910cde179833701d10e161c082a686870d0c47b43458492276a1a1c313067a084430a8842867b3b6c6c18f05031a3aaa142c675117909661b182a884470f44064416d86ea0e040b641e7872a1bb20d1cd51249635e20b6c057067a03a20a8c42f13ee109206ccde51c86089c67d40c987f605445cd857b02da032486e90f510ad03260a8837f0af605b427f852d0aca0c1423590f51fe6428497580eb0a1a146c0d18223063207a4863885707ee4d7c1f781390236044c2178827084a16740f3839508b611ec3208057016e096445180c911a226a451f40c98dae03642588a47152a2c1c0648b5281b3036444f4259842222745508ae3274e297a111c16d02a215ec18c90a101d613fc9758ff321ea0dfc2b290c710ae0fdc1f7811b022610bc41384250b3a4d7c0f3839508b61904111893f13a211644ef4223842222744e341e7a1ae49ac35891a483470db41348cbb03ce127c35a8fa5051a068a0cec3a71399054622b816d0af6020c0a8819d04c60974423866b08d614e43b283750cba088a0cec1510106115c2bd831d02da18c43068539050a437412c8433121241d40d3819d068a20b41b2859f12f10a160b68539118e09a4335855712820d9432e824704471644174415188ae0c740b6862b0c6618c4306857b09fe1594103851f044242645f7800f00ca0fdc10284f707de167c3528385069a09744c386bd050a0dd49818437085e040c0ea85b302a20b9c1d68907018e0d0c2fe85cf04461802142c1e502c606441424385870a09a414084a292f32484768903f1d89115e2bd816d21ea05b42bd90a10a3a0fbc9d184ff07ee146c9758ff31a421bb422b897914a127fe22c8ad48947128c21749f7a66610da4cec99d0051180635283ad05d6245c173867b120e4394063879506863a04245860082db05b41318cff010615e42ba841d07ad277e4d789ff0e52277a0b6c16d06324f3c1eb8fb107ee15e42bd8cff24e216da4edc5fb050d264e4c98b68934f14d44d349d193ee27e44e893e513b521168c78cd28347068c84888cc82db05b412c8cff07ae05b42ab81f90af21072421cde524963b7a418c2bb1252373a0b6c3fb02d9139e4218a508687404c35282e705d60eec8c7883082db05b427382630af641d40ce850722a24fb4102800f0026298c190828b108a4cac1a18365112921162198845034e0d94533ce9f1aee3b140c68ed094c70c741fb85b689cf09a40b6857b0106139c18e898319fd2116219939922ad139e8a8907527da1bb41908129208e0dd45318847108a0d2c17984e694c70c84177834b0d7a1a844f9416d8106044c08d816d103249c41eb91e919fd206640c85218bf61a820b6c57b0dda046409c813f0642)) (q (ReplayFast.packedGroup 6 0x5dc01692c1250a207419586d50f2a03443d58cd10b0a166c40381b701c2013c2c9456581ca169495b4415a4f61e9a157c2af08290e16361838489af1b0430d421b8442135c0fb84cb0aca086a27bc1e309ed1fbe0f086248e3b40444b246c792ee426220ec1f7083903f607e89388d730d3441844db89b6214234cc5e3275118e6117839d1c52265c71a4279a07209e230cc0db20ca05ea2dbc5e50a7618ea27dc27311be09b2261d081281a158a21fc03507761e7c391843f0f5d114e01a871d030210fe005810685670acc75743fd8c8e12243f7438389864d5a1bfc48f12e502ae055802886933a7c76882b71d610c9629390828593114c52086b321ad011e16490dd04ae09840238113064a0d248708819105a14821a4c2c9208a133c1928faf04ca098483f814121ba095c21f88950b6e08bc423432584ca098483f82af059204fc09c811924a2021c041874b208a133c0a090dd04ae0c64192889506ca4a741eb83f907960542192c2c9055e04fc09c808701061d2c86e863e8593095c1308047059203d44598bfd099e0aac1bf832506921af4482821e864b0c94836437f859203d4130825711662ff426782ab064a453c35d906d06910b2602390d520fe18ec1bf42b189f60ac41648eae86ff0c9412b826120fe14fc904821109f62bcc7f690bd00ce0f5a192c0ad05c3020c03b874a855f0abc130866a855f0b84157838317a6095c1bf8c211852302419283fd18950dfe1bf8c52870707f433542e1855e0dfc5f786c10d720e0c363866b04ca31ec34c8c390c72314c6108c3d1896309417086710c322c22335c66b028221f21bfd07f17de0dfc5e9822918850dfe1bf863110f90dfe43e83831f5a2fbc10386c706fe29423b6c10921a6488a128c25120ea09121efce411c52346c4628e3484a3020c03c8077016a079442a4193850609b2092c1e5010601e403b813b0326214a054c14b07a207940a48127010601e4272812512f218eca06917501f602a43b6921d145a09b41ef8251104925e61ea876492ab3a846bc82c31dbd250e41b883b138102be08c81e501060da487490b1015e139208ec1e50232250c0a480830239250e08c87650276250c270477f876237523b2c0830ec9104e04184130efd17e67d685f892870da48df48858aea4d8a302c6bb0d660f0c44243858d660bcc1c2444f8c0a113a46ec2b5250d1d4619192288e0f05048af40a580fe1d443838fef251e02941ac927e911b223431a88dc927f01a49da489b8c920d64a0f4097812e0ffa099d2e10266226a33cc6b30cf124a607d82728cab1954129472586e61c92485c68d0d0a12044c449078b06161454148f994c223de5388a97152a4f9453448d9899e132c60943ab834e481c8cb41d38756074a3bbc7771b9d231e4b682ad003e0172460c5c709e63ff245fc2091c75229e2a38242914700dc453469d8d6a1a723c4c36f0f110fee7ef845307f6493a02ec05d019d22867558ce7046a373a44ecd511b0608d466c488585ee0872087d161021e0cc243cc36d04e51a9e9608de28c170bbc45045bb957e405c57145258a8e4d72226c44d0a4a16ec30546078d4e188217dc2fb0c0e457a251cd830946336242bc081277d211e73e8f051d560c9478148438a8e209a41fc2ef24be4a2227ec4fd208520f6347883e906b07dc03580288b3316e42cc443f887e33e2415cfa110563e3c2798f8c905713ac415482d8d6a4362415c4ed1f21209e2798c348fab178c92847cf93fe08423dbc49307d20ffa3bed1ef1d811c0e4f883fe8d9f13943a5814881270e0c30980f901251a9627686a48bc3221c2f046cd85de42622eccabf106e2b8a049c0930bb11b2e47286cd11dd1a9630a85d08d274c9c51d463d9dba3c1c756810d1b0918a676f8e751d420c9476e45b79c5e390472183251c5116d61178f048af7275410489ba8af327944f3848913d915d643b931e89e301e4014443f99ca33ac67d832519cd107e21f8dd509e23b6a099c01f083e04ca097cccb025d155e15c8d7289c733642718cfa8a0b342c69782c31a39131e3238b34882f35dc4948dd2870b0e1420b44a99c8635941618e2e88cf3bec75382c11bb9108e0a0940487ef28ec51b845914650fbe1178e38873b33541178d1a870328945818aef0e522c22134c6930421086625284a909562d2207dc57b04320f541c08083043209a429c882d019203ec12e826303524fd40a5906d029a06541ba907710f221ec15289868703020c10c84ff04d215d406486eb0c7909a610c84ff019203ec131850c843315ec1c080fb04d201dc0649081281a098c9c38b9b0c1a01e4133825d01060f442a583ef07ee1df410c821b212e192c07b837506460e74710842304663b6c73e8d2b10823b9a211cdd51bae376c483843b01890e7668f8dd11ce63adc4208eb2843300542908375098e08621c0c0fb04d201dc0648263270e21f41c0807904ce097404185750af20fbc1fb877d073a0da400a828b00390e7612e826701061df41ce86ed06ea108c2db81130e9617ec996442392c621a490b43fb8d861a821c0c26901f601e403b80c904ce0974131836303d2408c35a8083270e0fbc3be81490516044c3b6428ba29a214490b4269819203ec131805284330e041458221038a06f40e584d706963ebc0a4416180ee108a098c63121e9) (ReplayFast.packedGroup 6 0xe54064844d2686071a064c0030866069c19e80e7086e121c03791b70bd6032447c853504222a645358907151a29cc36a8df081cf039c29a89c9023f27f44ee93e513a5039e2bd84a90421032605e80c9107614d410884a904122c0a064c0c903b2078452640c9817a036c388871321f21f7411c860704122c02052c147023d01f6274913502d901265cd8210804b0794012402ba7ca294a001ccff005641ec06480031a560994130825700923c0c44a8e7d2436151c2088673008e209c25140038192000c028c0fb1e05000e07388950056032471f80511882311467f907b006613d41db87950f3e1e6c3cc87470e461c2c3f58fef014a114c251904520fe133c20886730a161f0c2b782bd098213142a085431d5617447d786db05be084c7e5870b0002000c0ce80a102f205fc3af875d00fa06dc35785ed0245039e0648e3f005633fc83d82631e060edc3cc8fef0f2a1eac27a805103de31046228033074a095473e86f10a8e33444ca927f0b260c8c3248277041a1b5406f8fcd0e6e16a42cf82ad1d5503260158cff20f608bc2778cd30f2a1e7c3cd87990f561c2c3f58fef0192128c938907f1c821044073839d03a6225412a83ef1c520f7c31c800318361bc4668927f0b2a034c8ed802683a719cc3e1856f098a14d42e840e799fe032402384a2819300ac67f907b19a61e647f7822f03a610440648d1b04ca098412b8e41112a38a433982d50a8e447c29a856a8193074c208802b19fe41ec669879f0e161e54117843f112a098c720818d1c5e0fbc07380c90b7a1d343d98e28887f13bc16a81810ec1074e0158cff20f6334c3cf870b0f2a13bc117850917fa0e740e98e3901ce0fbc44a818107610fbe01983a504aa38a42c9807124b5074e67f802b0a122ff41ce907b09de08bc0ad84271c79056e0c1843e81930fbc777402b99ee337c11693790056032467c402b99ee33fc0ad8cfb243601241ce802b20fe128c67684ef076e1e543cf87990f561c2c7f781d3112a095467288c50de22654668925b24fe07640c1864920fa02f438741d399da1a341db415b99fe33dc67685c502b6128c0e9801300920e7407d8cf9076e13b43cc84c50b3e16942d18fef19ce33c415683230de233942de87c3112913b667b8cff0b8a056c25181d300920e7466f8ced074a14441db87950f361e642aa87eb1fde33942768cfe83a733fc67682050a0e33e40e98cd504ae098467289511129074e67f8cdf19ee08142838cf919da0e9428883b70f2a1e6c3cc87eb1fde074c2aa8ce509db095444a82d50a15074e67f82050a0e33e467683b70f2a1e6c3f587991fde074c67884c50b4a1f0c67388950e9a095419186f119c9056e67f8cf719da10449388cf9008e0e741db87950f361e643f58fef03a633c40ad84c50fe610a467a41d399ee13b466f851119fe168c0e98ce504aa225433985d10a6a15ba0adccdf19ee33b401c83a509da14440f793530c2a19ec37b90e502b61e52208ccfb0b6a390a1b3c8d904090d2627a9267102901b61ea806c85630ac41a441bf817a07aa0a3cbef028e06fc1168c24837f051c2968367037e2fbc1148bd286cf2fbc0a3822f16f50736064826c837f48746524147828e06fc5da4147828e310a0dfc66b21ba310a0a3c1cd037e437488c8146833b496c050807d04f504be15b9222821b170c57f4105825e2612068cedd01a2437408681050c7a437488c93ed033a04c4347868710fd067631890dd22324fb428190d50022216c13780e1260a1a744e58a5120ba1e241b38654820b104408290d500261a14783819d1d9e19ec346c79f0e461c2c22946858822041406884f9087d104642d8d2c821b041406890d5001e216c28f9299082234cc086901f1a9d104686a802b01a204143c9879f0e461c2c0fad0fd020d041686e8d8481c3140c0fa86310821034686e8d85223203440708105031a340a082c2c301ca20e438f879b23f23b72070c10501c1104687a872b2746242a070c85b01c23b3a082c85b069a1ec40c18f0702621a5c77f40d181a23ab486e911927da4354009885b020a3c1c0ced2bb06d61042082c6c1020a3dd40c08d4e820b1044346868510fd034642d80d101c3060469640d19d9e3ab488c8cf921aa003c009819d04aa00ac42d852d0f621dec0bb830503b203446268edd189239fc7208fe7074a01443ca859301c2041407381b71de21e3c403874d0712165c1b18abe8ef73b7472084f9254d1b5e27c8bc88d831b040c281811a991b0669f81831ee1181e36b84b68a1719cc27987a289a7239c51542f585ea21b2203c6db080d12fe3518606843f35e427491211afe142c30a84bf0d8235cc2d286a509a6142c2838d851afe18546bc83a5076e1e543cb87ab0de6100c6b2821f04ea334412a8d6a8d8335fc6bc86150a1612fc27485071b0a09546b5877b0d8217523bdc50b0a0e36146bf8d790c2a12fc3bd82551ad61e9c68589090de2231439480c68f4f142c6bf861504c212fa3bdc50b04aa35ac6bc8d7f09d2141c6c286150ba21b062d18d7d0e9a0c8c37884d384c2342a25fc4e90a0e36142e284d3176235dc33984bf0ba20af416385a31ae635f43a681a7020216cc6b2822f19b2011403b80290ef6186e3b4826e8a1717142968d510a1608cc0648d74865713b4890404f80fe13d41d2854702fa))) (q (q (ReplayFast.packedGroup 6 0x1d420b6c2291231048e06488d28213032445280cf26fe060402c805d083205b43b040a58192000c9c3810901f60292084c1470882050c04181010e9a0cfc02f84f0814b033c06488a5006a016402e8ef70bc204240528f0510463bba052c2291c86029471c41099bc237946ed80a58c2a48f202cc14700ba000c06493870882050c0a0888d06260ccc12d805904a61374463405d828e000c06493870882033c041805d26fe02941688de11252010412f83e300ee00a420c80df269200f4083c0c9019e0b441dd83b10f3206141b08fef121a3ecc1fa8dd8814b033c052803b020d02960a3800301924e1c6f0810900ba110407d82730006010406480cf010601dc01480df0149042627580fb1bc5041e08380fb26c1041e10187430f3a0324941841880c74c6452c405d80ba096c03181470192096c12e938700ba000c22081070d2e487c12986b7043d041e0a380c904b6229412e938700ba000c22080cf01062434083921f061623bc19a84e902b61062083c25b04ba0dac92c405d828e000c064938712220c7c0a0805d0e7a0ce4466828d0d7a176c128837480bb051c00180c9270e110402e8147038a18bc12d8911063e050c0a08247050612043f886870cca509c1ba40e7848e4a2a031c05901ce032445280cf00064e1c0a0825d020e236c48783e31b9e13ac0728063121a060c3bf4063819e03940648db700063bdc34b8427083225146ed83b709be16bc3ca8dd70f82018ca0083cc820f032445280cf020e24342138419083e37a436283b8820f033c01a80c90306042438f879b0832107c1dd40e7828e000c0649387028616e419982a912da0ab418e831905e60a0c06f883d019e03242f4837509d205d41d88418814b0ee420c4059828e000c064938700f201dc05280cf0286050407d80590326430407c8342819f000c06493870282230c6c1405980060f4406488a5006a000c07d85e1051a02dc9c38077014a037c13a8141019e10641dd83b90f2a0f9423d8747125608a402c40cf819203ec2f080df006a000c06493870282395420c83bb07720ec43ca83e508f60c4c0bb817d0f4208a4288820f0522375c26c83c68193000c02280c904ea033c03b80a502460a2412b824704aa050490e91350216037c26784cb00fa4a7c09d80e702020b241e6884b020d048e001921d2182048a085c17f1b05041e48486bf02f2042c0838925033a0eec3ca8747038e0b5424641c79d9a24b4719419d9a46060476241798e361c7c3d0879b11fa0eec6918edf1daa204c76241238006033c02280c900ee029406f9135099e487403e929f028209d435a81230632460486b82a904c2095419e890902fe067408583b90e363b7469192771ce9048e06486c30006033c0228077014a487448a8a50819f000c03b921d019e1b0c35a8637229e048c83888968247000c1e8921d253e20ac75f8e311d663b047618eb51d760ecc19587950f321e847f787f903a63ae446b81a704c2095413240cf8006487494f80c900de0a24146825704aa091c12480b7038a235c90488f106ca0d5434f8679262e121c8a78bd91076225c4818350819305e406480030246098412a8263019e18ec29f81c7217a099444b908d042509964158ebf1c623b0c7598d1f1d3a3b0473981ef0a220e9401c83bb0b4a151c87542138422225c184940706c60e020e3c147208a133c108813d04c60954130804500de22cc93780f506460d8c1b5836908d2104c05b90d106221edc59f89eb0aea20ec5a140cf800605e406480cf07a20412091c1790192048c02381c68247048c00180c902f218ec29f821304ca09de158821084cb051c09e804501ea4a7c137833f049a104a109c1790192071e29f863b0cb5048e07d80030192482446b817900ee18ec29f812324a2065a091c147008a020c0f28123008e04dc3ac808f04dd05e690e80028247020c47f40cf897a25fa064c147000601dc89a84e90282487494f804501060324091833d02fe039c1308255019e242439e812502d20dd4333819d02f203947508ead1d5e210c738419d838e06720bcc3b91dbe159475040e78282487489a833d02fe13a494f80450106039c109802901be05e476f8edd0c523a8416a867304ae24242b240cf8282487489a833d02fe01dc274929f060a0d341308255019e02dc0378091033a071c1ff84870b76250c4ac86e31579048e0a380c9000644d4267812304ca007c15584d7070a0ab497e831d01d20dac3764265828e44d4267926f043f017439e412380064a7c0918213828e110430d4123800601dc90e80450106245401440c980060c6403b9135099a13a40a0921d253e050c02280830866069c19e80c902fe084c073812321621fa4014825301be05e431442138632069c10941238006050490e913502fe501c5cd8143073e039c35883470245084e0a0921d226a05fc5cd831909d24a7c1308255033a071c10885350c2a298445f8aa2838f12a416181ef0a223a847388ead074a0ecc2a391a31085067676f8e431e0e3abc6978e81074a0ecc0f7851101ca151c3788795052e0ee2091d21d0246269c108417f843e361a0bcc3b902470b5415d8eae81cf48740a08a668193051c001921d028210cca038b9b063201dc89a84cf099a4a7c182804503fa020c0b78169102203fc49988cd20be05cc3b4826f069a) (ReplayFast.packedGroup 6 0x3e9a28ec6610d91145600785368a231b6c517426583860992238c6e308e1143e2f1884c8a170f7c60e44518a0642e2145c14105150fee1fd845085f70e1c38e422d845a14aa10fc12905f507e60fc821e8a130adc1678d528a0f361c75782b5053d13c68878eca89db05a483641cb839606f422e888289cf42b4001445788ae349a26fd0bd0c06292a26cc55b0abe048a171c77705820362067c5dd019d0ace17182b312e2379226bc46f093a1a62262c1cb10c5130652582b2897b086c14342ff8d7621a410782fe895b344c6ec8dd5129a0eda01bc8a3006e345401a8d5889570ef41eb445d8106046c3a5811308b912a615f8cd888f70c9c23d44a7808a012c0a5430f861e028a252c16b12c1128e2a183c0891b01ac94c4095812a1d2a0b4c07700f205a2240c4f7065e28da0cacde305823ab20c2ceb1030a3af2027c04f118906460c8819500ad11fe0f28119241511f6095918488e31b7c36c8b6a85670b3415941f58e12419c0c181f488d301c42c9445d811e148222dc0cb0e96220a105c20b044102160f08618804b021401240698b824c4c034444f85a6164210ec21d000511364c18002888316941619358884f11649d5427181f609c202ac1e90252015220bc1e920461ba45cd8417084e43d44a290a50005109e20b8426887f088400144278e02107e88c913512be000a20cc21b0005105e09481e90291104e940817a882315cc4a243f59f02205474843ef91ca0dd21bfc72f06fe27d424589f887cb0b2c49143e3810e07ea151c2111432116450a401f803e0a8c12943df86d61a5c99843cd9f6e4eaa1e4c27500361cd214ac9990291086610c8294809f086402743c7843241a21e0c2191f990e8610c9210873f0864560439d84321cea1c0c2190e3106de10c81b686a3086437e434784321aba1a2c2190fc90d0e10c873881c71a3c34380e2867f0f6404d942e807700ec4448dd4807700fc01d8d788673105c35c85571aa10cde32b91a4865b167c872432786260bbc38040ab810602aa17ac5bf0a1d09760f4920a8433129c25284ab1696124c10c8327086108669e1825d05ea10b4215847d08fe1aec0e191cf043109761f682f5085608647ef84ab094e129457c8b4b12ce481c2df8b15066e097425284ab07da0bd42158219094e2d2c9038b150b7e259c7ef8af907922094406832c866f0bd425584a50bca179c196cac9169e4f945a8432b8e0a491a193c41b04310bd625584a7094a4f2c5a542f38f6a1f2c20486a908e10a5614a8643235d017e098868f00bd0ba689493d082c3003c00b816085bf184497f8be685bb077c89c4117810617ec12482dc810b020c08b813701090b762728056859304ac1d0902e858b0f3c0014193812a0372005c52d001501a60348192856317347a842ab842e47f214fc86527e20b04193429782ae0cb2116c22d044a08cc736422d9c4608b46e04147828e1da2132c14705e903860a380e084bf051c39e4125828e049204ac1470129023e0a3808e84bb051c2274257828e24fa128c14709cd08a60a38336843f051c33a4213828e258a107c1470959082e0a3898083ab051c16240f9828e03e20e9c1470ab1071e0a388ca8383051c44c41b1828e1a220cec14710e1064e0a3886082ff051c3f84069828e01a20bec147088105e60a3856082ef051c28a4087828e021a0b6c14708b5048e0a382e88213051c16e4107828e0752078c147038103a60a380f081c7051c0744057828e015a067c14703f225ea064c48f03ba2b3481a93ee814b0aec15e8d8680bf051c43f868702610046008805e810b051c0f2872c80bf007c1a240158252005202ec48f036101663a9922280a3199c345868f19d6014466c8cf919da355c01e83bb0f323fbc3cf87450e161c8c4a4927f19b6339412b845319a9014683f8ced0d1e33ac37486e719b60164215928319e633c43ca805120421e8485c851d19be1fe4677405999da1404028ccdb24960ae402980031772339a001c14700a2002c73e80fb1e0603246f09361019e00ec71f81ef00064e1c0a18141010610641d283bb24c2492c3ca8f0511b60b442dc937f24de017c13680410ed200a406f810128263b9c042820b0691002e00180c900de3bdc06780510016229420c841f01f600d41dd87991fde1e6c3e4879f0e161e543d580a500fe0f8c0ad8cd11fee028405e853510761182005c1470192000c9c3800b0832033c01e841f26fe1da4020808300ee03ec01483e301be041c1dc400b8192107c77b8419019e00f41dd87991fde1e6c3e487950f560e9402c834d00a2029413383e30a8e265493f805d0a6a14c41e083b108ba155400580e301ca17c42e48643114e16c43c1832c814b38a41148dc480bb032413383e3083e3bdc20c80cf007a0eec3cd87c9258215b429a846107f2123c4864059828e000c06493870ed2010406781430106106420f83b91bd2037c072802900be492c6ed8dcf0b8647ca028c0c9014a014402c825b26f9016602e812300a2032477b8615014a033c02c8419223e19cc12f83e280a303240b6937f021201420b6c25b0149042606780c91bc200ec02e812300b2400c3a0873f0fd63fbc28540a581922294052810904ba03249c38ef7019e017409180590bc205b46f08f0321be3aaa0b6c0350c2a084418f816d1b9e15943b6829f0cce)) (q (ReplayFast.packedGroup 6 0xf9c1e38459157217c686385dc8bd72afc55e86e1156e03ec4e080bf0bd305141ec83ff013610d22f2cabd003a284455b80fb13822afc247814507b2178627883fe88df11bc34c44f1957e0fc41fc80ad01362adc4e080bf157a1b8400e8a1109e210d42d6848b0a5a2aec1eb816b010517762d391e489e30ef455e8abf13822adc26fc4f117cd0b562e28390845333ec16a8cd8840b129c10241258252137a012c1250049083e114820e8b330f7c2cc42ff8d620bfa0fac03d03e9176e07d88788a2b03ec49e40f38a0203ca00bc0170a2909960dd82648b6b03ec3ea40d181f6034210cc5f30431159607a85f885d3046417444f785861592092c14102490bfe35e82fe879b004c08c913c82f309b40bc822283d70f340f54481865e13dc2da848084ef18ec29f82768187030c9d544bf8786000a23bc17308ee1c0a252c93509490d2e2e6881f105e0a9e25f908e850703d41a54251854e0aa400c929082f3094414181788b7b0204244832b277d16ee18a8535080e1ab446745b583be26aa2d8c9cb20f100ae5118a55143600ac515452381f60dd419090b701d61d9c07990b88107020c2914133810604ca2a6c0830a990026041800889db020c27645938106164a066c0830199135e04184d6852b020c14a42ed81060bb204ac083012905a604181688327020c0c944af810612ba17ac08305e900560418014825b020c09645ab81061b3a145c08305150cd604183348b4f020c40644838106120a210c0830841165604188748383020c0e0456b810619722aec08310bd11be041846e8a37020c412416f810605ba27fc0830ca513ee041874a89d3020c8d4410981060422272c08309c900a6041802886ef020c1bb44978b2a125a266d223101e496a118c2311d6513062958cce846337541188cec830b35d475f8eb3030a00f49588fc488fb10e48414455874a32c2208c0d909c60b5c81b43f7892611f21f5d0f314390ed676e86731dbd0e2e6c28a451e0d0d062d385ab06850cde3069086859f074400142bba5f6470c20242b78b023f4a12ec9cd138e12244e242538026000a111c6cb04da093493e420987f21672002cfbd0009015e02b819104460c0a031d31500c507de3928a3a83eb0aec36b41db908a000200fc01f1225075e7dd91eb004d071e17792168337046c0fd4145a24e470c8644131925e0b3c15b8d728123091c439405f94c2082455140518cae4f32009c131093a0144837801300a20f5483a40138a0218c42f4809100a242e4009808301f6017c4e5826b01160fc488e843101660f3c1ea92e122a24a84320909d03364972048c01301f6017c1394051828a046c089813f0272050421585010c6242e4009808301f60f3c04883f1010e26740cd85fb0a3204c4333940700be0cd4190826b26620d04435889f00a214ac1da87950f321e847f788fd1f6637641138e3681230f3c08d8113027e050421585010c6242e404180fb07fe066c04887b7133a07142088420833718c49d14091a83a0fac04880f0828b004c0a085010c6242e49af40e18dba188485d84b68027437490e915120ea18c40a283210c26075c09482e92436004c2808bfd01f6034404183050a5a017c85c80e126ee03ac29e819b21ea431c28d81110cce318c320900907161b440fa87f70ade25742cd829d100e28dc1fb88f4828b437490e91510c6209740a281e901c24ddc07590f5112215740e341cf83be076c4d64151817e160c815913281e713a426684cf09fe140c2d885b5098223640fb9149002e094c27d860523d246dc0e7866707f20fc4a02856b02a2118c19b82e7122e14ac1dd87950f323f247f7924901e639fa19bc98b249600c4769924d1db907de87b85b509820dbc0fb84cf099a217c19082f70362085428f83cf08aa10dc0a883370e9513062dd85b1099e1304525850311c513062dd850312010f9626083e48b7716d41b785b10a76133c2dd8915055916ee44b915f0d661aec2bb45b589fe49422d8c4ff06d649422d7c74d14a11656800820286fb0a441be45938cba42022c8c08f04d915ee35186a90b3510560718374845308a420a457395e217dc596456da1921f7438981e1203a08dc5cb456b9baa0504295856b07e2096c1338dc91bc515ae6ea82670d4d15861b5909c804b01dc03c802488b7081c00540098dd60022042c0bf0b060212066c54d22b2033422d454d8b1a21ec2c788248a130d8c9e740a9823202a2283d0350a0d135e07d84d68a0f076c2458c2c801f003c00b82150f99090e8a5889b0a9a090a1e3c5830dc247120fac79d12120ed476c8d7903ea348a06ec07900ee020c27280dd0291087e10f92168733055c32483c686cf107c89a81e906320a6c02a84cf073203d485a42ed82de11f20e8c367001e0742166c237045e0bb214fc29f0a0e0b342844391862e14d428b83910d5a208200dc27500361dbc0714295829a052403b8094833f106c9fe4163823207940418294803b02d424f801d0ac2079408c819f038a04940b1401d8232127c00e456182324bba0cdd3a30335155699c855482c3020c0b0455f85aa35ca052c0a51241156e1b689408ab32a9c4e68a65274e2baa0ccc26b033209b2063d2ab018d155e0d490dd0005137e8e0914e8603137c1804555957e0d4c558453783c607844f5452b806600fc66d444f889e) (ReplayFast.packedGroup 6 0xb5c01e404f809e0f3c082404fa23214b401e808112aa04c41308255074a13e406889090a0a0edc3ca879f0f321eac3858fef009e33646b98d6b0c1207cc2d28c1b195a4a3c91b927f0c02034c0eb404f8586339c60f804f1ce100f60c08edf02da3c142778d87007a000c0c680811d5e098413182b501ca34bc01c8ec3076e1e543d5812f19f6095401c8d2f076e1e541d28e8108d232b20c6c16d000606047828edf03a20b1c761826104c608dc697803919f60edc9de879504aa09d43d59374830305b42c5816d00061c040a18d871dbe00f40b68f051df6466c3cd87c9062616cc81e818101fd05b60b683130326063467d419387a604120c6cefb02da3794380831320263b7c6c3806f26aa1e6c20887c90a3e123446c85b30a7a060677183371de505b62968edf18a2361c281911919f62ff4697816d076e013c3cf8e810e461c2c12a84531da105b601c80d104c60b1a092c8e5024904be0e893bd04aa09d46688e81031a39c207fc32706262234190839500d102ce052803104ce096c3338047007202cc1ef80ff007623ec96085470a8a0fc473b40ff81fe02941b780b30bc60c842f380ad04ce096c27d812f07e21652097c01307be178c31f8a508167029407f849d00620dac1b7837304ce011c85b812f0626044c0a080b309ae0c82059c0b3015a139418e83030a4620d41eb412f893a24c2092c2ef04a103fe01880a506d6099c12d804701fe04bc0b687010236044c52591bb09b6133c092869517c21a84145850c82db04bc0188047056504be02380a504b600c409785e70bbe1a3c34384bf008e000c9fa805300ee453485284af03961a82097c0ff025e1a3c343816d12f904be1b5812f11c20a7a097c0ff01d6043652582b281ff178c37392050e0215941594031814a00c42f182110d0e1a3c1b783bf008e0c5c45d83210026000c17b83c3003645344f94031a80a044c05282670072096c3338047015a020c07f924b006233b207fcde51b8a13cc93f87f70f3a13046ea40318072221c018924b092e39d207cc04704d502960598047280e029407d849d1396022c39285b50266020c089892708624a8407f8561050a0ce41aa821108d622f2052c0fb008e12744e592510bce022c09980a509ce0f5a052c5b500261432023cbff008e0fe421b4081924202942af8eae80ff0e8c6e2406583fa113c1d782b91d5d00e60328cf907aa01fc01c877c80ff019467c8141005d00e60328cf907aa000c0328cf907aa3c0c445802f02823b0477c861d07a23b840238d2d1dba00e4030898d20fe3c1c667879b0fd61f2409790871d5a3bc421481930c950196040802f20fe01fc0328f031e0e185477c407f80ca3c0c1658081005e03e404080651e0608bc72081d11d5a3be42d280651e06020476e8cd30f361fac3cf870b0f2a1eac445802f008e34b401685d50ba20af476782551cfe32b403f923701a61004247824281030194037937280cb3b7401780811d8203440098de31e0e4a0c113879f1c821d1403283f925a210bc086819480cb34b476e80811d8200bc0688de325061e7c3a280131e0e06ac76782271c824b440ca929905de01949898106810302042e940f9a0fe3c1a040d0dd005f11440178f0301a2378c6c28edd00260e2a017c0f90a5a114467c82351bc600bc1678eac805f3b746c2802f031a3c1a017c88b01f23b746c28e030f2a060429683a508a233e40179373001601c45ff81d11a5a3ab40ad81f301ca3bfc377808107da3ba20c0c0f926e23b742288d850016074475681811a5a2ffc1308f0703ea3b3a0c0c0f919f2222c76e8d851c061e7c385847d00fe39fc12a81db03023b3a23ecd8501f233e401780a088a33be407c8cf91d8211441158e4088a311447708ec1079e361476e80f919f214a4035802f1e06187423e80c488a303e467c8ec10ba60ef407c8d8519f23b042cc8f030a063b7427f88dd0f3608ac75687c91c82147c228860d12ea421c77885c302024a849728c1909260f9c5ff83fe8b3303e467c82cb846e3b0207cc0771dba361416581430bca000c07c8de3243a0744783818d1d5903e676e803d1df23c0c8cd879b0f924b8c756903d05de4a3477084cb24c23c1c99585b301f23bc421290870b32183460e45e59dba44640098de30717498478342cb9b0a3b74760838b0f261e7c3a291191bc60b2c968438b9d823c0c3be921d0c760e2a2f0c98d000513fe3c98edc88ab14a41f98834888f27344e389a30ee226fa05dc0bb01b50f6e6f18dd30ce63792104c5e307b5070600e8a36837b4d04240418587e208220b1c98f090103760b183f907e233a422a80ad0106037c06e825b0226061206eceb71d6603ec70783b30f2a1eac67480ad0106037c03b804104d603740e081e9027a35d42238e7320e60c8c1ba890107be22c206ecce9010606f444180dd01ea1d5a22ac3d519d1103613a832305150a9e3698535054e1ab4354929b0c410a9e369859b10021ffc40d87fb054d100630a91f90f8e11821edc0fb0b6a4ea427f891c877f13c42f08abd003a284455f89c1156e124c55d849d1586191c9fc840b090e160c0ec80bf0dc2328c1de814507b6056407d88d523422ae41df840d087610046648ba1193a15a422a45e181f6178400e8a11157a17ac2458abb156e03ec2f28ac308de084455f89c107b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c87d87df23ee12dc9fb8ad5090e2b74097c41b0b61049e02d80af077e042c530855b143603ec56687d72072014411e83311595042e2ad8a1b11d223b48c094071562162457540fd815e4f3c1df40f991d223b41b1836d1562162450d40af80b61b941c389c901f22bac8aa8a1b015e44dc3c787df01f902be0f28119069a1554057816521d213840c4809b016e121c21a40f981f2084402d8127069a042c3f1879127c5042e37289c903c21a0425b87cf090e04ac85781a50216286a093c6e5269644dc8b687cf0f1e121c09587df215e042c50d83730349042e9fb8add0b7e177207cc05b01f244dc8b6878f090e1f7c07e820915d503f64e481e123f62b3456e8043143503e61c3834d0b6a2bac1af8555023a286a06ec0bf0dc217a200dc01b0bce0bd204ac05b0dc2078407d87df0e2a1ef425b8ecb224e121c89840879346286c8938a1280b7271c02d83bf03be2b8c3718087116e03741c7878f0e2a025411b901d1591025602d83bf138e077c57186e3010e22dc06e838f0f1a200c04a40dd869a16d4242811d06ad02562cd85831591016e04a805b159102564e381d90ab6286202dc095155e0de45718583010e0c149f480fd15ce19245cd821100b640c45694095a3020d8c52f89c715c6021c04a93cf042102562c184070b0e1ff41158370810f025457189c7010e0c7c18c940704222a8457386db0a6a0dec9d385ef14be46045648aaf0b0619241e0409595c6271c1df86110f1e1ef404a89c715c60efc37180dd0bea2b2206ec9c715c60efc308878b21f6077c06e808715c614d41178211063a152c07c8aa081fb00a45718b9b042214d41ea92b2810f00f4043814a81f347dc5694087938e2b8c07c83bf0c221e3440180870422172c56440f9807a07a4043821115c6271c4b7900d029a2a8409393a709f6063452f4087938e046450c81d915c6021c2968b9b077e03762248ac8810f021c04ccb9b077d021e4e38ae30c221e3c3de8087012b0ef45f38ac8810f00f41eb407d807a33a203dc05505c2403202cc36f0b69014607c826e807f00fc5a389eb16862cfc0218a3b159a1b8429b805122fa29ea028c03f168e2d0c59f804314762b343ec87fb0fae1de424786e104ea124c0288b11032e1ca43b8889b0c92032414b8cd10ad2016433e4051807e2d1c59f80431476123c4f58b430b3a2ca41ec81448087059c122403f83ee00fc59f89eb168629ec046849901f64dec1ec8050807f00fc021849901f6014605983fe808705c40e181b900a212641f38479085e0a54a1585e7086206ac19a403f8cce2d0c59f86e10a6e27ac4ad89570ca2503c1ec8b29017e160c1e391270f6a1eec04687fd14f62fd420d8b1116620de40ab8381088a0d1c2bd864d0c9e4ebc27585311ff900f6759803f1aea010c941879f0e8a2014925803d008600fc1ea802901f601bc759800325061e7c3a28d7512923ac49258417057e3a7441483df030203741f740438052374201fc0431d6600a407d8077026e04f401f8dfb2506492c3ca87ab00fa3d4c1608f1303f60a54022807b010e3d041ea8e8b1a7208b42a78841081a090203eceb301f600a401f8dfb25061e547e48137027a10ac7a18295008a10b47a08e8b08ca3d3201fc0291ba23acc27a813d026e046403b80431d7603ec01f92830f361f242d58295008a021c742924b250a4b0403e83d50c76025423083ff00f6040c037848701320d8424386d50052124c41b80750e522ce458b836304e102664d787af1749025629a82b080fb04f409b8077008616ac04380fb052a247a014d21d00fa00a4022c07703f100a603e8255008a025488c807704ee02640be8028813301f412a8095223244d407d882b008e037c484808102160ee47628edf1d420ed427b40958a92245403e8083049a0ab203ec07d22320b3c03e804701f602542a480fd086e2454441808307da026204ac07d22322454023804500ee13ec04a820511664cb42658695000501f6097807d2232000c88c804500c2087c08985fb0a4204c420c412f80fa075c030821f110604ba0ebd119000504c63618706825f1a8425e86c322bd01f60eb8047008a03ec89a90d5028201f4211810b02620cf489e812f06460d9c1ba412f807223cc30a8e810de23b7a03ec1d7028210dc89a804521aa011c07d81db0072042c0988909227a01f409786910aed04be1ba8169011101f602290d5226a05040ed810b00fa1aec9cc8a51042225541dd874f025d076e14d841e83af011c07d826e839713649d141c5a7d22e6c87a401f803e09b20cac6e1142e4fda034c0fb04da0fe407d826d015a046c0cc826b01660dd40ca81ab0c660714296806b060a044c09f831d0bf6041c2908069090205c42be829d09e2221478041c581f609b4056819904d6046c1ba8195035618cc0d5837500d60c14089813f063a17ec083806902e20e0c1fc8f010bb106ae190821509f50656144828713b61af40e2828283272364001418d8022092410d418183ca04640a440058a8a3ecc00292c082db4c1c22182de80d7094c0a0816d0a5201ac009842b064905b60a0801307ad04c669784571a56040c6918909074a466c3ca879b0f2e11043f586f31a3a04c469285b3000504c669381030b8a168c30a9253209e1a949218d1d1a3e03ec06880391a26100c0e88d1a81a3) (ReplayFast.packedGroup 6 0x3c02f80fb0072273402d82110062268c0248acd002a26ca024c27500be003c4e685690036213c02d89a303ba123c5669155015e1f5c3ec83bf0ef240cc3fd9181137e111c6af81270b523f4a018c00f0036026c84681a1093e0efc12e88b71d79006e03d805d00b6006c45b815c8037006c024800f00b600c44d1807b22aa273402e821101f609a404389c5091622a441b89bf060a13b45fa4087892a04ba00dc049001e016c01889a300f645544e6805d01f60d348b6934b090e122c13489c51092006c85b4049801e017c02e821100f6016c01889a303ba01244d9407b877e003c03d9407139901ee02e821100b6003c01889a300be2b3406487dd137e200c8c080738a2226ca02ec05b001e00c44d18073139a03244df805b091e003c28483bf01fa01744d98305019901ce00780311346016c07d80590b6a143c1df834d138a141c2644031801e016c39289cd0ab604741df89bf06a645b4021825c802b1f744018510801f00c400a83bf00b6017c37080fb093a11bc108807b001e296c02f8015077e016c07d8031093a11bc039821080f701ec04d83ff07b2449c3de83c702a21e3c30e861080f702fc37082dd03d618742d6407383c201262c285168063003c00a83bf00b6017c07d803122aa29940ca804915c2124c06e8ace8093017c02d8015077e00c48aa848b15c2121c0078a65011a05d437080fb159e19641ec859d07fe0d9413e4031801e005401883bf00b6012453280b5128206841a68a5d091236ca024c03100920d344a04049817a017c2c28015077e0a3c02d4031801e00541df805b03c2017c3708a01143e0c6c9ce8365021619dc24383a7242a167440387bd00610056a03805f00e6016c02493cf0422156c00a800f01f6287c0ca855915c201ec05687b68093012402d81e100be1b84039801506de45f41b1800f0ab2109c09a8ad880e7003c00a940714c900562ad805f00e6161402d86e1002a1d7c403883308b6166a039c00f00e6156c5004073801e017c02d8acd0fba200c5cd82110b96296a00ac05f00b61f7c38a87bd21922b340df8487013601ca007c0fb001e121c00a855b01ee0e9c02d848f012a03941c9830506de078401c8671173608448858a150632021a07bc0150092017c00a809506de003c02d84870ab6287c2458ae101ca0e4c18281e10c1a14d4051831915b2021e8f2806b010d039600a809506de0394007805b0ab6287c2458ae103c2017c5cd82110a6a07a481186b30d6a4b540888ad9061e2a9a072c0150092003c07d801500be016c24780390ce2156c30685350c3e07a415190230d660b2204ac015241200545cd830501f600540288249001e121c02d81e100be0844a0381e90632435c35985350072028c043811b00d604cc3558ad8810f10dc0b0894521ea10fa039c0fb07fe00c61ec8086802b0efc007848701f60054018846f001e016c245805f22aa2b842438acf033e2b64039816d02b901ce182830d0b6e2a9c094909727e6129410b83e707d20a540dc842080630054007848704120efc02f800f00b600c499180b501ca122403986110f1e025456740e5801e02d41df805f00e618443c78095158d01ce243830501ed00c61df801500be003c243805b0dc2010c50f8031060a0c34506909727e6129410b83d907ce146c509863b0a5a0542018c05f001e016c0f086110f1e1e3438a87bd1006284c043901d1d96062c03985bc802b005402d81e1001e0efc02f821101ca199c24386e101f600c41a6836b269644fc22c87870f1a1de440185350a2e0e4451a857b0afe17142798571216e1fdc3fa879d0fa61fac1d985d72472167c098813d236e4c941e782ad1e4504f602d821108b20a8c2458ad08263118c96a8491052e2ab2018c05b03c2003c1df805f0422005424386e101f600c2072c05f00b6121c37080fb06e600c616a869e802b084402f83bf001e016c0f086e10a6a22dc236839113de19c4567400f80be016c86487e30f2203941df8611116e03ec02d805f01ca0efc6d9834d21921f8c3c881310062184418280f90bfe003c1df80150e6104468e981e90252117402a403180b6017c86487e30f2200c49f483bf1b6618441a685b5116d00c6018813100b6017c86487e30f2203ec1828611077e46041b7851500a2416412581bb24a2169c08882aa826304c409e8aa7280e04c402d805f21921f8c3c8813d154e1c9450680fb077e36cc8a0834d01f22a6a09ec05b00be4324098805f0fc61e443ee8803027a08442e58a9e827b016c09e8a0d0133455404c413d823a156c54d8307077d04c602d805f21921f8c3c880e50fc20efa072c0e5280e016c02f90c90fba200c0988ace81cb156c02d805f21921f740728a13100604c2072d18100b6017c86487dd100609d40728aab0263172c02440e5a1921f643fd90330fae1de40f086e127de19fc01387711abe027c0728cd10e421d52093c7790dc24fbc3248d5f0cfe0e841ac87710aa241f42d282b68217189482a40fd80b6077402f905502ea0efc8b6834d0b6a1fbc3f340bb80e202ea07cc24700a102be29785812569017e02d80af077e017c1b780f915d5017e02d80af077e27240858a61024e2bac9e083191546017c9d98aca80bf016c05783bf139203f4108810b024e2bac9e0831900be2a8c182855b14361b740f080fb0eb6)) (q (ReplayFast.packedGroup 6 0x2ae02480a380de1d9202cc1e10b06471497a832b10ad012601185fd00b22e1c59380230092016405193ab0fba1c4c06b809b0341028e2fe8b8714610166024804313490126011805913da197c3ee880302ea267c4f4885910ba0cbc4f0858325ea05ec2b485670a62124c0248d05076600a43ca86170e6e1f9c32185c9236902362498ef480f7116c8864059804617f45c38b2b065e008c2fe84b90fba1c4c06d80bd170e29dc2fe8b871276123c25c87dd0e26035c04f80db017206cc0d780bb10061f6c3e28175164e24dc03985cf00b2399c888857b0d5a15fc2c08569236a4abc2258b210b8a479202cc48f09721f7438980db170e24dc593893b01ae027c05c80bb0fb240cc299805907761e543778153000101ce1a68cab271d0166247804989263e1a011c03f009200040e080a300b22bc4184802280b3028c04681c1164a0cbc59e89e7007e03ec2ff807b22be453c1488207215a01cc29682370c76407438690390ef21ed48868d5f224e29e458683d9042e091c02c40738bfe453c103915f05222cf436a8583065e279c07d81511f760f6440387fd0e2a40e43bc901d221a357c0378a79161a0f5c2c982a500e501ee2ff8b2d167a1b54592858313ce00f475d914f029641b485683d70a5a14ec29c815100f63eec1ec843b100e120c3c293451669028e04681c106c22c941978b3d13ce00fc0518ccb1fda0ef4148807b17ce467c2968237046a1ee431d876b0b8a0b6a051c439011a00fc4f38b3d164a1834578830900fa00f475d845f0f92152c3cd83bd1f6201ec66988aa811b2cf459281c113ce00fc182831d0046152c1de8fb1001601ea011caf106f6279c59e86d5164a02fc2c1832f1296251c596857302420e6410c8b0d011a008c3ba877321f61ef40db8803073a05640aa93af0b3619142b486fa804704841bd8b3d0daa2c942c1802323560b3453c829107820244263408d82420dec4f38b25017e2cf42c1901d27c21c443868a7921f60d441a1824706fa46aa042c4d7007d012626b8b40807f02340248b3f010a2d1c01f8b390a6e47ec3ee87130fae1ed424489eb165202565cb8be7228e4072042c049007e023459f89eb01f61c94349849d01ba2ca202fc0f321710126024931b011a14d407d8001062a017c3928481010a028c01389e300f22c82042c48101f6023429a931b00be14d4042858300f237344d2848b13c9021629a8b23146224dc49d93f70fb61f7440d8803010d01e60a8833f0b59017e24e808d01f6279c05983ff07b205445924049811a012400e888500be02545a0405f811a017c037853500f227b40428b2a80f30234024801d110a4c6c24084b70fba200c3ed881b0b760002024c05f00ee01e4014806f011a05bc24984e9015602bc0d08115009102be29a8481016202145958b211462123c05740b1933e278c057c45901460c5430b40ab93ce007459284810b0d017e98d808d0a6a03ec02f89e7003a12040558487164a02fc2e58151100e0f6438a832907fd02ae02f8b41003a023404ac001062a0004242800e80bf023404a85350eca12044d28a3d00be052c83a8305014628cc1fb8885172e28c202fc9a50902046c00088eb0b9a017c09580ab090e21dc17e83cb05d902ae29a92ab0d5a038204ac08d0a6a05d4197809513da02bc000831501462ccc058906d015502c604689ed01f60c84520919308522cac44280dc815f27b41978175029641d418280a3166602ae1fb8885172e2caa04ac08d0a6a123c56687df012a000204cc647268a462483e4095862a0d841a5408d967a253c4a98b43011a01bc1748a3900020c5404a8b450b12188c2e68b0f08b246cc0558b2e812b2d0c0008315011a01bc174931b167a03ec05980951d76052c83684590206046c5978a39093a13a459b809700ea47fc98b40958166023403782e914722d0c98d8b3d13d203ec190849d07fe02641ec83d7164e0ef415d8459165e02bc04a40999686000418a8b3d13d2078429683cf0146332c597408d96862cf44f48099165e116496587db103617b40f080fb011a0c1405184bb0a5a171400091d5168a501424e9251028242dc217836b07ae42b42d7409996860264046c08d00f9026604c8a3908fe0f3403b83d10bc1026604c80af82ae056458780aba52a2cda04ccb2716864c6c59e8321012b27a405f919319963f7c59b83bd08164fdc24582f30fad023618a8000810f165c18a859b0b761ab42bf85811182188203dc58317ce40a47dd40738a7615741e4916480bf120451b8a3b221628ca02ec7a924e5016e2d3940480b3130c28d4049816202aa01ac5cd0b923032018c7290001006e24f942d07b211ca007c5cd054d0006007805b01f6000439289a3003616d42878059069a271425083be8037006c1df88b7001e016c00d83bf00021c944d1883702ba122c13489c5004f16fc2f8401ba80e000607d8039001e017c02d89cd0002268c56687dd1006006c108804900e5006e00789cd00b6000404c89a2802b260c005400180020c14007801b0136016c2ad83bf004e20da000c00f01f600e400d809b002a05d424f80010e161e7c1db8ed9004f068412e4015802a183402f80fb0072003c4e685690036016c4d181dd091e2b348aa87d70fb20efc3bc90330ff60e6c1a68363137e111c3248d5f004e41f401a84cc802b) (ReplayFast.packedGroup 6 0x1c543de8803150240745f3914700b1002e013800d001626dc5488535062e4ab4540400b801a009c37180fb00ba26ec00e8a0922aa2a0c54c8079116e002c37a816d148647a46658a8880bb00340f180270dc614d418b846d24761e2c3c6881b100622d445c80870001009e0068a8f00ba2a549f1878f0fbe007450386e51372077c25c915527ee116454b8a8b004e2a1a02ec00d151e0074503915509ae2a5a02cc5831f7500260048b9b007b006c01e40098012052a024c04f0e01002686e805910f614ec07d84d700020acc4b5804909ba170c004915307de0dd412d82a5130e06a202cc0cf0c4e18b429c851b03a603ec0cc80390a4a06a4118852b250a4b0436a80fb00a2000431385390a5a146c02c857d0a9a166c363880906c61e44006816325bd016602885e30a3a261c95e942906e9012607d853b208a1574024826d111e21ec1f8856280930754127810c802b005401e40438626000201fc001062609644464023860246ea00dc00d002b0c44000400d801a008c00d81e1010a00fc00a8b3721921f5c3ee87b50e2602545914015810a003400a803f803a221200ac0230036078404285fd096e1f5c3ee87b50e2600545a2809516550056011801b03c202142fe84b70fba1c4c3eb87cb01f60054593901d00de1d9451c8001268a46cc1b0840b0b8a219c03a401583c212dc3ee87130fb21fec3eb87cb0f6a025401f83d901de28c400a80750206026201fd10902be28c408e8b0a801b010c01f80230036021407d800d000228e42498a3101ba160c0cf8a33147a07842fe80390cee19b402483d907fe16740b584a50136011c0568a2706ea020c84b85ad115a46c45104049a24e05443df852d00161c5c85683972039003601f801b010a00340118493033e07842fe80fb00922d145998b2b017e0374000805907b20ffc2ce809b1626137c1bc815708860e7a02ccb4503c217f489381510f721efc3da876b21f61c5c3fe8ecb203a44b40c38183045e08dc16c91f70522425c57a40498926078456687d70fba1ed43898049129e254c2c48b27161e40742ce930300de0f641f384050aba12aa024cacd0fba1c4c3eb87b5091e124c0cf81e122fa012453b80010e522c2c33180910b3a481c98191a5075604041f3808327e615745c6404983c2025200dc085004600fc4f489ed003627940248043092612044d2899f13c241542c180010fae373439490390a5a275c03886630122481c8d283ab0202020c5c693f2809300fc00d819f13c9006e02489a5010a27b43238023091217f401f80fb00361e0408e811903ca275c8ba8001035a273a024c023010a27b419791fb0fae1ed432385fd13d24fe420587df091200344f08583256a01244f185270015012621d843d081206d41a2400d807e135c006401586c20002006c015004617f402c8481001a15d425a87dd0e2600fc03980bb0fb21fec3eb87cb0092253c4a98b451472191c884934508162c9c76583dd013e4ff45978001081e0d8437783fd1fc21a6a024c073004617f402c8481001a15d425a87dd0e261f5c3da809500ba01ec01185fd00b212040068575096a1f743898073017602343d287a10f5a1e5401185fd00b212040068575096a1f7440180491dea03ec1fc83ed07663e047c483e125923512046c3c50fda144c209405d80f6016424080230bfa00342ba84b500e61f5c3da80fb17ce02347cc8f9b07f2159c1f68f7b1a8e3e4c02e92c8811b008c02c848100e617f40068575096a1f5c3da8be700f61f2c51893450816205c162407b80e6008c2fe8059090200342ba84b50fae1ed403d8be7165501ee01180590bfa00342ba8073077a2cac5c39125172d00560068059166e01cc01185fd0aea2c8c00a8b8680e701644d280230bfa12040068575096a1f5c3e589e513da4d1488487dd100627a402487d9206640e44f0858307ba4bd495a853100e209d40399191193a0d041d487711d22091c4eb40738fce1322038c07b1369016603880b501f6008c2fe805913da00344f2857909661f5c3da87cb00e60f6492b407388ea06bc89989e080e30164011803f016a01c405b80a9004a1d92038c0a30185016601185fd13d22c9c0518b86809314cc2b48596801b003402c8049134a02d469340498092008c02c800d00de1d9451c81eb017e28c202cc00d004601645a289ed03d602fc595405980e6008a006c023001a01c402c8073891e023200ac015172d01c62fe8b4513da29f450b93aa80b30124006809b004617f402c89a5093606f44f489b50b0a008c25c8e670fae08bc45789e080b30124006802d0136118c0118059034228e202cc5fd03c212e48be805914ed003601185fd01560124057802d08c6003451c80591461003601185fd0156120402480af09721f64819807104ea00b407d809d00e6253c4a98b450b12123c5878247195600041a68153001a1be43cf8755047e3a6474b83b707da0fd2039c0ab015e02740248481005a118c01185fd00e62cac2c191c525ea4f6c2a288570a663efa039c0230bfa120425c87dd10061f643fd9033009202bc038848f002a4f6c2bd8b970b0224dc49d8073236a15fc7f0800102a617248534015807e01bc29682371d760c7400a40af807e012401189e913da26944cf865f0fb643ec4f08583256a08dc1178ebb063a067c4e791f713c5))) (q (q (ReplayFast.packedGroup 6 0xbac0ff82e704020eec3cc8fef074a00e41a6830503da04e414d8071011e003c01180270ade00ac94280d30b12123c2a183eb1639003e0ff801703fa001c053823505ce080423383bb0f3e00e4175826d0f361f2438587951f92003c027848707da245c1f08feb172e1182007c1ff002e07f4173820107761e647f780390e66016424383ed001e3ecc48b4059802e07f40ff8007014e08d401082e70402119c1dd87991fde1e543e083a500723c0404b846300b23abc06c8bc504fe095c77980e908ed016600b81ed0582171c3f9860f183e1804251404f83fa09b408d83ff022610bc4f88116803307f4136823d004a01ac00b800105d607fc00380a7046a0b9c10083bb0f323fbc3cf870b044e0d34182800d009e0da4123805d00161e1c00c8278809f00340358001004200e418283cd06ea199c2b785710902150414e40258002013c0098017000e07f401288a1046a12a2027c01703fa0c4a01ec3110019009600b81fd0626004c46d4021802e009200cc0bd0182028200bc00703fa005c000803d003201ac009889305a2227200cc03d0002006400b8021009e015607d8051048e46ec525831d01d5013e0fe888c8043000400b800703fa224c169858a8033000401e80170032004c366800703fa008416980d88043001c0104019800200f400b801901ea01ac41f8055009d0066000803d002e07f44468003195e00646194055800e1342027c00703fa338201ec01703fa0004027896a802f016402a803d002e4c4c07a811b0bf6041a02cc03d002e46ec19980551f5e133c26e80f5000e046c4ed80cd083a42e41eb4055807a005c0d38fad01f607f411183f9085d002600480ea802f00f400b82f100aa016402a8017007a001c02bc2ef05e203d41c2806b01f6046c48289db0bf604fc80686b501261c9c02b4055807a0464003803d201a005c09f82f101ea0e1403580fb03fa017c1b580b31192015202fc03d002e0c741778003274614640f3820e802f00f407d80f5000e07f408d805f0252053400b89051016066c140941080bf00f400381fd0252403417f80610aae014c17c805f27461bb41094061800e04a40c791e900120f5a02cc299032101563a68375036210ba01ec03d00aa004c02c81930a15016601e8055002616e40038059265617044b480191e8e05fa02cc2ef0005015601e804f800e07f40d480530083140400490b8807b00f400080410b6610ca020c1fd0082034481b4041800e07f4271403d806207f4380924a8063001c0fe8230804b0eb47824007800e00c401e4007800e0f540014007808207f40278031000203ec0a1813b04e64e3403086ff02820154189800701c6009421284c522ea25148a6405581f60492003c0fb04e60c4c20a80e30d6e0cec003817f1289013e02081fd039900c601883d3173603ac020800100de07f4494836f06c643d41f2804f028201f2018c001008207f400180fb04da018c0184041808201bc03e8059000607f402a8063828605045cd8319280e0004852894501fd01560208059000602d4037807d0286050407d81fd00aa0d34031805100e6000403a833880e707f431a81a280ab0fe4006806f00fa03ec9b081470106037c0a081fd00ba1e3c38a807900760154039888c80f30fe40a081fd0076050c0a080fb00e601441428075838e16e413f860a80e703ec01c813b028601dc04d806f0166096c1ba816907e2061406b817706fe09d473d8ed906923b92031c2d1000101761c492a5039d0166020806f00fa05041e98013009d01560fe803b04063f6c0d1404f83fa00040828312808301045cd801a808301dc1ea8233044a38fc1828041009e485c110858f1952139445b800d03d211740a4404f80ee010409488b7001a07a402a83e30535011600990dd009e0002018c045082d009e4378b668047047c4fd400b8016008c0379407004e00c40018683201a4382018c00100162e6c87a80490aae4034521402780160004a038b9b03d20c6402c805d0062018c00180eb004e01c618c81e901f60c2c136803f0272023a031c0fb21c209942c8830a8063002c18c806300162e6c18c802300de01c412d8363008e501c02c80010ab603ec01c80eb21320aa406c814f11a21ddc01882c10b9a01fa038c04700162e6ca03831900b200040f4806301d64264514844f01b1018e521800280bb13549d1821c804f4374027402380160174000836d06c60dbc01381e91736008c018831519d20c6402c88f719f614d42e68cf714da29d407582931452339a018ca0914e600c454c402380162e6c000836306de00a40318417051604dc011800321ea0aca031c02900162e6c1b783190282016490b803f01d6000a02ec00b01f600e45cd920923060c64000805900ba00a40a0888c80bb33ac67d82290ce60b4c54c8a9719b614d486e8cf680b3004c4a2821c804f0164005836f06c6000400580271522234418a831900f901660058b9b00162a3c54885350ab648248c18a05152600041b085cd1d9a004c76840279736002e031800b003a2682005c0fb0072009c006800b09ae0164031807100ba0074501405d80ba19dc2b6883680e30074505406380b2002c26b800d004e03ec0ba9155137a2a14031805da26e36cc9f5878f090e026c3de914480b3002c26b800d004e26dc54981df003a281466b878f0f1a) (ReplayFast.packedGroup 6 0x3fbc3ca804f000a0d8c000800701d6292c03285a503e60e94019807b007214b4005825b015a010427d927f132a013433885cd0c02031c0e4400b800e000c9d1800501d6044c09c80fb00260dbc08d826d00e2021c05384fb001601b2003c0010006004c446800506c6000c00984330e9a010a002c00307aa000c00980fb000a43740038051001a183429c853b09b201fc02780b90a560cb41bb400d81f60014003800321ba24a408c8051047a004c182800d001e00e403f8063017214ac4cd91dd014a1f9a007c005027e0c8408d80fb000e000c86e808b09ca24a40288055002e009404782ae800f001408c800500020d3400190dd0206004c182852d01f60044306800f001a024c01c807f00c2013c2be805d0a5647e43c587870f2a43e43b5876300b2169487286670cde19a4003837506860c8c03a82e5054203b4214802280230014000834d000603ec00990dd09fa040c182800d002a004401c807f00c2013c02e8031074a14ac66792a70f161e1c0f7820d0f2a02f43b5903900b2169439b85410a8e09ea008c015000a04fc09c83210236004402b8017825a1b0c05080b4802b00341a68305000614b4103805d1ed601d2007c53b0a7218ac08481230ad60dd2002c005079a000a002c003008a0014001801300860c740098880800b00040018005008a004c446400580060114001801301f613f40008321090203ac9d1800d060a0c4c23d832705f601fc03092a7000a1e3c00f8715013637ba002c34d05220c1400682fb0f161dac010878d1006454404e857d069a004c182852d086e23842438471202e166c5b285cd16cd000e00a8017001e001403b920906c6000c0f490230d6a04dc05580b4802f003c0a08015800600540078005201a005c02940158006001418c8982801f003c00a8001082e001200ac14b001f0014007802906320052007c00f000a0c6418f9407002a000c85283f9128a10da00ac1e902c20062007c0fb000a09cc1ca839306c614540008319063e05840bc8313128a10fa002c005002a007431d907f003a006c007401d802a00140a0801c802b003401380150295009e002831d004e00a42264027800a0c1400680fb005e183404a807b09d6009c037803b00fe0eec3cd87c908c240443c590f90006081c03c4027800a007618e844c800b006c0024017a08a132c3e84005802e01f400280470052052c83f83d71d7614fc68f80031d6600b406284392159005e0028029064204a48238005000600a41eb83210252011c07d93ff05ee024400b907f009604fc05d809f0146021c04c80a9265a014403383fb0d6a1af462e8374802f0004190802907ae4ffc04881d101f6454483a8017003a095404685a701010076014915127fe009c04b805a802f1bb400b8051010202140ce401784aa022435e8026800b003c00e8004801f1a0c03e4005806a000400680fb000a05040a380831c1e037c007806300fe01cc1ad83b0801f0fe4037809b001a0d34059847106ea05a40c2825f016e03541bf8068800b003407d801700a208f41eb8039012a018c03f83bd07e2003c1ae802b017e043c0024017890200341a6825b01660fe42388375071a06143c5878d1036200c07d803900fe010403483a50a5607c44ca80170b4100d6494834d01f61204006806b00de05047078037007200d402e807f00e60edc3c7815b0f3e1c54034870b07da00ac058901d1fd501ae494834d01f6000400680af020601ac01c8095006a017403d807f00c2013c3c583b7080218543b5879b106e01643f585a5181902be1eb892901f609b41908e0f012a00d403f806100e6056c117806908f600c49ff80ae80333e8c001400b8032002a05fc0f90015015602a800a80af015c005407184ea01c2003c0070e91007e13a801e8177115400540b9800e0f6a05ac45d001502c600384ac815f039c00540118022002a055c275051502a6482800a814f17ec00540a38aa6002a050d1d30015027e1f9800a813b0a3400540998196002a04bc58d001502560038de08127001c5e84091842e002a047c27f00150236125800a810f092400540858502002a03fc0071ba901ee0038ddc80f3001c11c4075800e08ea039c0071aa101a60038dde80cb001c6e74063800e374a030c00719b5017e0038dd080b3001c16c404f800e3792020c0071b8900d60038d128063001c6db402b800e3762013c6a10015009610a800a8047001c6ed4021800e0b6a00bc535010d003e1a7835b09a5001e07d800f002e001c0fe8053035200c402082b32495003e012806b001e005c0328000803301ac1368247049209fc0c8891b072603c40748477279205ca007c025000207fc100806b002e001c0fe8039014e08d401082e707761e6c3f58023001e02d412d801907260d8c28f8001002e01ac0fe8007014e0b9c14d9099041609d424983f11e02149448b918d069200d474040198166096c05a8017069a0c14006837500ba0c8c43987870f1a40e4401800100d6005c00381fd014e08d40108023004e0c7400c402783fa01a484c4019801a02d40358001002e07f400380a7046a00841138471004e002c00c910d07e20fe41c184b0804f07f40344019a036002a007c019063e003a011c017000e07f4171400f80320094000806b002e001c0fe80a7046a008407583630726176c28a826d0396)) (q (ReplayFast.packedGroup 2 0x40347d7400180160014000800321ba0aca005c003000a012400040078006001400384a721a9001e0008005007a017a002c0051736000c00380eb000a00a40098141063200fa003c005063e000c02280030026000400380050016113c027400b863207a40758a28800f000c07d801309fa01fc030881d0f32) (ReplayFast.packedGroup 0 0xc1ea8005000e000c0e2800b000e001400180090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29525 : (runProg 6 (evenMask 217) (s29525,get4 s29525 0) p29525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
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
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h76 h86 h88 h90 h100 h102 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29525 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z879 20),(R Z5088 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1989,(R Z6276 u108 108),Z1989,Z1989⟩,⟨(R u127 Z3056 127),(R Z7243 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4134 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1168,(R (R Z5484 u103 103) u112 112),Z1168,Z1168⟩,⟨Z2344,Z6492,Z2344,Z2344⟩,⟨Z3202,(R (R Z7410 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z452 65),Z4426,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,(R (R Z5647 u112 112) u120 120),Z1392,Z1392⟩,⟨(R u113 Z2569 113),Z6838,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,(R (R Z7563 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z688,(R Z4696 u112 112),Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5988,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2811 63),(R (R Z7091 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,(R (R Z7743 u98 98) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),Z5116,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2115 106),(R (R Z6350 u24 24) u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3093,(R Z7284 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4180 u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1261,(R (R Z5517 u90 90) u112 112),Z1261,Z1261⟩,⟨(R u102 Z2394 102),(R Z6556 u98 98),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3229,(R (R (R Z7491 u24 24) u88 88) u98 98),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z531 15),(R Z4482 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5726 u103 103),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2632 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R (R Z7592 u98 98) u108 108),Z3418,Z3418⟩⟩,⟨⟨Z720,(R Z4753 u72 72),Z720,Z720⟩,⟨(R Z1657 u88 88),(R Z6081 u108 108),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2914 49),Z7127,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3642,Z7852,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3918 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),Z5178,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2197,(R (R Z6389 u24 24) u88 88),Z2197,Z2197⟩,⟨Z3124,(R (R Z7318 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z314 15),(R Z4354 u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1297,(R Z5540 u90 90),Z1297,Z1297⟩,⟨(R u49 Z2514 49),Z6668,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4532,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1491,(R Z5749 u112 112),Z1491,Z1491⟩,⟨(R u49 Z2701 49),(R Z6992 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3493,Z7665,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4815 u72 72) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,Z6148,Z1783,Z1783⟩,⟨(R u113 Z2956 113),Z7186,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4018 u72 72) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1119 86),(R (R Z5428 u90 90) u120 120),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6416,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3165 127),Z7352,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4402 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R Z5580 u90 90),Z1343,Z1343⟩,⟨(R u113 Z2536 113),Z6768,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4552,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1519,(R Z5867 u120 120),Z1519,Z1519⟩,⟨(R u113 Z2745 113),Z7050,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,(R Z7707 u108 108),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4851 u72 72) u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),Z6204,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3002,(R (R Z7212 u24 24) u88 88),Z3002,Z3002⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z922 20),Z5100,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2002 u40 40),(R (R Z6294 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3063 127),(R Z7248 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4142,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),Z5497,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2351,Z6504,Z2351,Z2351⟩,⟨Z3213,(R Z7429 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4450,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u20 Z1396 20),Z5652,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2576 113),Z6884,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3378,Z7567,Z3378,Z3378⟩⟩,⟨⟨Z692,Z4708,Z692,Z692⟩,⟨(R Z1627 u24 24),Z6008,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2824 63),Z7095,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3615,(R (R Z7761 u98 98) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z974 20),(R Z5134 u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u106 Z2169 106),(R (R Z6358 u24 24) u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3101,(R (R Z7293 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u86 Z281 86),(R Z4314 u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1283 u90 90),(R Z5521 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6572,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7497 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4498 u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1468,(R Z5730 u103 103),Z1468,Z1468⟩,⟨(R u113 Z2636 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,(R Z7624 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),(R Z4763 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6100,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2927 49),Z7137,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3980 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1052 86),Z5185,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2204,(R (R Z6393 u24 24) u88 88),Z2204,Z2204⟩,⟨(R u63 Z3128 63),(R Z7327 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4364,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1301,(R (R (R Z5562 u90 90) u103 103) u112 112),Z1301,Z1301⟩,⟨(R u49 Z2524 49),(R Z6681 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4538 u112 112),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1497,(R (R Z5824 u103 103) u112 112),Z1497,Z1497⟩,⟨(R u49 Z2712 49),Z7008,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3508,(R Z7680 u108 108),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1799 100),Z6166,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2972,Z7194,Z2972,Z2972⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4030 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5440 u120 120),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2304,Z6436,Z2304,Z2304⟩,⟨Z3182,(R Z7391 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4409 u90 90) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1363,(R (R Z5584 u90 90) u120 120),Z1363,Z1363⟩,⟨Z2541,(R (R Z6794 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4636 u103 103) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1534 86),(R Z5871 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2764,(R Z7063 u108 108),Z2764,Z2764⟩,⟨Z3564,(R Z7723 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4856 u72 72) u120 120),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1906 102),Z6228,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z3013 u90 90),Z7216,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z926 20),(R Z5104 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2099,Z6316,Z2099,Z2099⟩,⟨Z3079,(R Z7256 u98 98),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z233 65),(R Z4158 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R Z5504 u112 112),Z1235,Z1235⟩,⟨(R (R Z2373 u38 38) u42 42),Z6528,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3219,(R (R Z7448 u98 98) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u76 Z486 76),(R Z4458 u120 120),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u20 Z1405 20),Z5661,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2598 49),Z6895,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3394,(R Z7573 u108 108),Z3394,Z3394⟩⟩,⟨⟨Z703,(R Z4718 u112 112),Z703,Z703⟩,⟨(R Z1631 u24 24),Z6028,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7102 u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3619,(R Z7768 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z984 20),(R Z5140 u103 103),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z6368 u24 24) u88 88),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3112,(R (R Z7308 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u102 Z291 102),Z4326,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1289,(R (R Z5529 u90 90) u120 120),Z1289,Z1289⟩,⟨Z2467,Z6596,Z2467,Z2467⟩,⟨(R u127 Z3248 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4508,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1473,Z5741,Z1473,Z1473⟩,⟨(R u20 Z2654 20),Z6959,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3458,Z7642,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z734 15),(R Z4767 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6114 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2935,(R Z7164 u108 108),Z2935,Z2935⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3996 u72 72) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1059 86),(R Z5189 u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2237 u108 108),(R (R Z6397 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),Z7335,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z354,(R Z4374 u90 90),Z354,Z354⟩,⟨Z1305,(R Z5572 u90 90),Z1305,Z1305⟩,⟨(R u113 Z2528 113),Z6700,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R (R Z7521 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z618,(R Z4542 u120 120),Z618,Z618⟩,⟨Z1503,(R (R Z5834 u103 103) u112 112),Z1503,Z1503⟩,⟨(R u113 Z2727 113),(R (R Z7039 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3521,Z7686,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4834 u72 72) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z6177 u24 24) u88 88),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2986 u42 42),(R (R Z7203 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3742⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4038 u72 72) u120 120),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u86 Z1127 86),(R Z5451 u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2318,Z6448,Z2318,Z2318⟩,⟨Z3194,(R (R Z7398 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z434 65),(R Z4413 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R Z5604 u112 112),Z1370,Z1370⟩,⟨(R u49 Z2545 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,(R (R Z7555 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R Z4646 u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1542,Z5902,Z1542,Z1542⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7077 u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3575,Z7728,Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4893 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z6240 u24 24) u88 88),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z3030 63),Z7224,(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,(R (R Z5111 u90 90) u112 112),Z962,Z962⟩,⟨(R Z2108 u42 42),Z6336,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3087,Z7266,Z3087,Z3087⟩⟩,⟨⟨Z244,Z4172,Z244,Z244⟩,⟨Z1247,Z5508,Z1247,Z1247⟩,⟨(R u102 Z2382 102),(R Z6545 u98 98),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3224,(R Z7481 u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4466,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u76 Z1426 76),(R (R Z5702 u112 112) u120 120),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2621 113),Z6911,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3403,Z7585,Z3403,Z3403⟩⟩,⟨⟨Z714,(R Z4728 u120 120),Z714,Z714⟩,⟨(R Z1653 u88 88),Z6052,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7112,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3635,(R Z7787 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z5145 u120 120),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2189,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2189,Z2189⟩,⟨(R Z3120 u108 108),(R (R Z7314 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4339 u103 103),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1293,(R Z5536 u90 90),Z1293,Z1293⟩,⟨(R Z2479 u40 40),Z6616,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3252 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4522 u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1481,Z5745,Z1481,Z1481⟩,⟨(R u100 Z2681 100),Z6980,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3465,Z7652,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4810 u72 72) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6122,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2947 113),Z7175,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4005 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1109 86),(R Z5420 u90 90),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2248,Z6404,Z2248,Z2248⟩,⟨(R u127 Z3154 127),Z7341,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4380 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1309,(R Z5576 u90 90),Z1309,Z1309⟩,⟨(R u113 Z2532 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4546,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R Z5860 u120 120),Z1510,Z1510⟩,⟨(R u113 Z2738 113),(R Z7043 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,(R (R Z7692 u98 98) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z760 15),(R Z4843 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z6188,Z1871,Z1871⟩,⟨(R Z2991 u42 42),(R (R Z7207 u24 24) u88 88),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3759⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4046 u72 72),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1150 u24 24),(R Z5460 u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2339,Z6472,Z2339,Z2339⟩,⟨Z3198,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z446 65),(R Z4418 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R (R Z5628 u103 103) u112 112),Z1382,Z1382⟩,⟨(R u49 Z2549 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z679,(R Z4682 u120 120),Z679,Z679⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5968,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3589,(R Z7735 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4900 u72 72) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6256 u98 98),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z3045 127),(R Z7233 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z889 u22 22),(R Z5094 u103 103),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1990,Z6280,Z1990,Z1990⟩,⟨(R u127 Z3057 127),Z7244,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4136 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1171,(R Z5486 u103 103),Z1171,Z1171⟩,⟨Z2345,(R Z6496 u98 98),Z2345,Z2345⟩,⟨Z3203,Z7425,Z3203,Z3203⟩⟩,⟨⟨Z459,Z4428,Z459,Z459⟩,⟨Z1393,(R Z5648 u112 112),Z1393,Z1393⟩,⟨(R u113 Z2571 113),(R Z6846 u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3359,(R (R Z7564 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z689,(R Z4698 u120 120),Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5992 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2814 63),(R (R Z7092 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,(R (R Z7754 u98 98) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z5124 u120 120),Z969,Z969⟩,⟨(R u106 Z2116 106),(R (R Z6352 u24 24) u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3094,Z7290,Z3094,Z3094⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4184,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1273,(R (R Z5518 u90 90) u120 120),Z1273,Z1273⟩,⟨Z2401,(R Z6564 u98 98),Z2401,Z2401⟩,⟨(R u63 Z3232 63),(R (R Z7493 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4484 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1447,(R Z5727 u103 103),Z1447,Z1447⟩,⟨(R u113 Z2633 113),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R Z7594 u98 98),Z3420,Z3420⟩⟩,⟨⟨Z721,(R (R Z4754 u72 72) u90 90),Z721,Z721⟩,⟨Z1659,(R Z6084 u108 108),Z1659,Z1659⟩,⟨(R u49 Z2920 49),(R Z7128 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3943 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),(R Z5180 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2198,(R (R Z6390 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u63 Z3125 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4356 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1298,(R Z5541 u90 90),Z1298,Z1298⟩,⟨(R u49 Z2515 49),Z6669,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4534,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1494,(R Z5750 u120 120),Z1494,Z1494⟩,⟨(R u49 Z2705 49),(R Z6995 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3495,Z7676,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4820 u72 72) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),(R Z6152 u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2958 113),Z7187,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4020 u72 72) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1120 86),(R Z5429 u90 90),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2295,Z6420,Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z7360 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4404 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1344,(R (R (R Z5581 u90 90) u112 112) u120 120),Z1344,Z1344⟩,⟨(R u113 Z2537 113),Z6778,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4628 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1528 86),Z5868,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2750,Z7052,Z2750,Z2750⟩,⟨Z3553,(R Z7718 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z768 15),(R Z4853 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),Z6212,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u106 Z3003 106),(R (R Z7213 u24 24) u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z923 20),Z5101,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z2083,(R (R Z6296 u24 24) u88 88),Z2083,Z2083⟩,⟨Z3068,(R Z7251 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z226 65),Z4144,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R Z5500 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2352,Z6512,Z2352,Z2352⟩,⟨Z3214,Z7432,Z3214,Z3214⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4452,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1398,(R Z5655 u103 103),Z1398,Z1398⟩,⟨(R Z2593 u98 98),(R (R Z6887 u24 24) u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3380,(R Z7568 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z694,(R (R Z4710 u112 112) u120 120),Z694,Z694⟩,⟨(R Z1628 u24 24),(R Z6012 u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2826 63),Z7096,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3616,(R (R Z7762 u98 98) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u20 Z978 20),(R Z5135 u120 120),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u106 Z2172 106),(R (R Z6360 u24 24) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3106,Z7304,Z3106,Z3106⟩⟩,⟨⟨(R u102 Z282 102),(R Z4316 u90 90),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1285 u90 90),(R (R Z5524 u90 90) u103 103),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6580,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3240 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4500 u112 112),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1469,(R Z5731 u103 103),Z1469,Z1469⟩,⟨Z2645,(R (R Z6956 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3454,(R Z7626 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4764 u72 72) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6104,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2929 49),Z7146,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3990 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1053 86),Z5186,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2212,(R (R Z6394 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u63 Z3136 63),Z7331,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4366,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1302,(R (R (R Z5563 u90 90) u103 103) u120 120),Z1302,Z1302⟩,⟨(R u113 Z2525 113),(R Z6684 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4539 u112 112),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1499,(R (R Z5828 u103 103) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2717 49),Z7026,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3510,(R Z7681 u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4824 u72 72) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1800 100),Z6168,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2976,Z7196,Z2976,Z2976⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4032 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u86 Z1124 86) u88 88),Z5441,(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2312,Z6438,Z2312,Z2312⟩,⟨Z3184,Z7393,Z3184,Z3184⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4410 u90 90) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1364,(R (R Z5585 u90 90) u120 120),Z1364,Z1364⟩,⟨(R u49 Z2542 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4638 u103 103) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1535 86),(R Z5872 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2775 u22 22),(R (R Z7068 u24 24) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3566,(R Z7724 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z811,(R Z4857 u72 72),Z811,Z811⟩,⟨(R Z1923 u103 103),Z6232,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3018,Z7218,Z3018,Z3018⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R Z5107 u90 90) u103 103),Z943,Z943⟩,⟨(R Z2104 u42 42),Z6320,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3083,Z7257,Z3083,Z3083⟩⟩,⟨⟨(R u65 Z237 65),(R Z4160 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,(R Z5505 u112 112),Z1236,Z1236⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6532,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3220,Z7460,Z3220,Z3220⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4460 u120 120),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1407,Z5662,Z1407,Z1407⟩,⟨(R u49 Z2606 49),(R (R Z6903 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3395,Z7576,Z3395,Z3395⟩⟩,⟨⟨Z707,(R Z4720 u112 112),Z707,Z707⟩,⟨Z1644,Z6032,Z1644,Z1644⟩,⟨Z2860,Z7104,Z2860,Z2860⟩,⟨Z3620,(R Z7771 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z985 20),Z5142,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z6372 u24 24) u88 88),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3115,(R (R Z7309 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4328,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1290,(R Z5530 u90 90),Z1290,Z1290⟩,⟨(R Z2475 u40 40),Z6600,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3249 127),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4510,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,Z5742,Z1478,Z1478⟩,⟨(R u20 Z2660 20),Z6969,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3460,(R Z7643 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4799 u72 72) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z6116 u24 24) u88 88),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2940 113),Z7171,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3998 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,(R Z5190 u120 120),Z1075,Z1075⟩,⟨(R Z2238 u108 108),(R (R Z6398 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),Z7337,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z364,(R Z4376 u90 90),Z364,Z364⟩,⟨Z1306,(R (R Z5573 u90 90) u112 112),Z1306,Z1306⟩,⟨(R u113 Z2529 113),Z6712,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4543 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1504,(R (R Z5835 u103 103) u120 120),Z1504,Z1504⟩,⟨(R u113 Z2731 113),Z7040,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3522,Z7687,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4835 u72 72) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1854 100),(R (R Z6178 u24 24) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2988 u42 42),(R (R Z7204 u24 24) u88 88),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3747⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z4040 u72 72) u120 120),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R (R u86 Z1128 86) u88 88),Z5452,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2319,(R Z6456 u98 98),Z2319,Z2319⟩,⟨Z3195,(R (R Z7399 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z437 65),(R Z4414 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,Z5606,Z1371,Z1371⟩,⟨(R u49 Z2546 49),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R (R Z7556 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z669,(R Z4648 u103 103),Z669,Z669⟩,⟨(R u86 Z1546 86),Z5910,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7082 u24 24) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3577,Z7731,Z3577,Z3577⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4894 u72 72) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1958 102),Z6244,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z3031 63),Z7226,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z5112 u90 90) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2110 106),Z6344,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3088,Z7281,Z3088,Z3088⟩⟩,⟨⟨Z247,(R Z4174 u112 112),Z247,Z247⟩,⟨Z1248,(R Z5509 u90 90),Z1248,Z1248⟩,⟨(R u102 Z2383 102),(R Z6548 u98 98),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3225,(R Z7482 u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4468,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1427,(R Z5704 u112 112),Z1427,Z1427⟩,⟨(R u113 Z2622 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,Z7587,Z3412,Z3412⟩⟩,⟨⟨Z716,Z4730,Z716,Z716⟩,⟨(R Z1654 u88 88),Z6056,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7113 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3637,(R Z7789 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u20 Z992 20) u24 24),Z5146,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2191,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2191,Z2191⟩,⟨(R Z3121 u108 108),(R (R (R Z7315 u24 24) u88 88) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4340 u103 103),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1294,(R Z5537 u90 90),Z1294,Z1294⟩,⟨(R u49 Z2509 49),Z6628,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4523 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1482,Z5746,Z1482,Z1482⟩,⟨(R u100 Z2687 100),Z6983,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3467,Z7659,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z743 79),(R Z4811 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6128,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2952 113),Z7176,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3684⟩⟩,⟨⟨⟨Z113,(R Z4006 u72 72),Z113,Z113⟩,⟨(R u86 Z1110 86),(R (R Z5423 u90 90) u103 103),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6408,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3162 127),(R Z7343 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4390 u90 90) u103 103),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1310,(R (R Z5577 u90 90) u112 112),Z1310,Z1310⟩,⟨(R u113 Z2533 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4547,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1512,(R Z5861 u120 120),Z1512,Z1512⟩,⟨(R u113 Z2739 113),Z7044,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3539,Z7697,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4845 u72 72) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1885,Z6192,Z1885,Z1885⟩,⟨Z2992,(R (R Z7209 u24 24) u88 88),Z2992,Z2992⟩,Z3760⟩⟩,⟨⟨⟨Z194,(R Z4048 u72 72),Z194,Z194⟩,⟨(R Z1153 u24 24),Z5462,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2340,(R Z6476 u108 108),Z2340,Z2340⟩,⟨Z3199,(R (R Z7407 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z447 65),(R Z4420 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R Z5639 u112 112),Z1388,Z1388⟩,⟨(R u49 Z2550 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z680,Z4688,Z680,Z680⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5974 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R Z7086 u24 24) u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3591,(R (R Z7736 u98 98) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4901 u72 72) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6260,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z3049 127),Z7236,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5098 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1999 u40 40),Z6288,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3061 127),Z7245,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4138,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1174,(R Z5487 u103 103),Z1174,Z1174⟩,⟨Z2347,Z6497,Z2347,Z2347⟩,⟨Z3209,Z7426,Z3209,Z3209⟩⟩,⟨⟨Z465,Z4446,Z465,Z465⟩,⟨Z1394,(R Z5649 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2572 113),(R Z6874 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,(R (R Z7565 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z690,(R Z4700 u120 120),Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5996,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2815 63),(R (R Z7093 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,(R Z7758 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z972 20),Z5125,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2135,(R (R Z6354 u24 24) u88 88),Z2135,Z2135⟩,⟨Z3096,Z7291,Z3096,Z3096⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4186,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1274,(R Z5519 u90 90),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6566 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z7495 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4492,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1452,(R (R Z5728 u103 103) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2634 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3430,Z7604,Z3430,Z3430⟩⟩,⟨⟨Z722,(R Z4757 u72 72),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6088,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2921 49),(R Z7131 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3958 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,(R Z5183 u112 112),Z1049,Z1049⟩,⟨Z2199,(R (R Z6391 u24 24) u88 88),Z2199,Z2199⟩,⟨(R u63 Z3126 63),Z7320,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4358 u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1299,(R (R Z5560 u90 90) u103 103),Z1299,Z1299⟩,⟨(R u49 Z2518 49),Z6672,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4536,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1495,(R Z5751 u120 120),Z1495,Z1495⟩,⟨(R u49 Z2706 49),(R (R Z6996 u98 98) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,(R Z7678 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4821 u72 72) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),Z6158,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2965,(R (R Z7188 u24 24) u88 88),Z2965,Z2965⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4026 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1121 86),(R Z5430 u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2300,Z6428,Z2300,Z2300⟩,⟨Z3175,Z7375,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4406 u90 90) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R (R Z5582 u90 90) u112 112),Z1356,Z1356⟩,⟨(R u113 Z2538 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),(R (R Z7542 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4632 u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1529,(R (R Z5869 u112 112) u120 120),Z1529,Z1529⟩,⟨Z2753,(R (R Z7054 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3560,Z7721,Z3560,Z3560⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4854 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1897,(R Z6216 u108 108),Z1897,Z1897⟩,⟨(R u106 Z3005 106),(R (R Z7214 u24 24) u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3842,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z924 20),(R Z5102 u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2095,Z6300,Z2095,Z2095⟩,⟨Z3071,(R Z7254 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z227 65),Z4146,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),Z5501,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2358,(R Z6516 u108 108),Z2358,Z2358⟩,⟨Z3215,(R Z7444 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R Z484 u42 42),(R Z4454 u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u20 Z1399 20),(R Z5659 u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2594,(R Z6891 u98 98),Z2594,Z2594⟩,⟨Z3392,Z7569,Z3392,Z3392⟩⟩,⟨⟨Z695,(R (R Z4712 u112 112) u120 120),Z695,Z695⟩,⟨Z1629,Z6016,Z1629,Z1629⟩,⟨(R u127 Z2847 127),Z7098,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3617,(R Z7766 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z979 20),Z5136,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u106 Z2181 106),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3108,Z7305,Z3108,Z3108⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4318,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1286 u90 90),(R Z5526 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6584 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4502 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,(R Z5739 u112 112),Z1470,Z1470⟩,⟨Z2647,(R (R Z6957 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3455,Z7631,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4765 u72 72) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6108,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2930 49),(R Z7147 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3665⟩⟩,⟨⟨⟨Z88,(R (R Z3994 u72 72) u90 90),Z88,Z88⟩,⟨(R u86 Z1057 86),(R (R Z5187 u112 112) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2229,(R (R Z6395 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u63 Z3137 63),Z7332,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4370 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1303,(R (R Z5564 u90 90) u103 103),Z1303,Z1303⟩,⟨(R u113 Z2526 113),(R Z6688 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3262 127),(R (R Z7519 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4540 u112 112),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1500,(R (R (R Z5832 u103 103) u112 112) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2718 49),Z7032,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3512,Z7683,Z3512,Z3512⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4825 u72 72) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1817 u103 103),Z6172,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2978,Z7199,Z2978,Z2978⟩,Z3735⟩⟩,⟨⟨⟨Z139,(R (R Z4034 u72 72) u112 112),Z139,Z139⟩,⟨(R (R u86 Z1125 86) u88 88),Z5442,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2313,Z6444,Z2313,Z2313⟩,⟨Z3185,Z7395,Z3185,Z3185⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4411 u90 90) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,(R Z5586 u90 90),Z1366,Z1366⟩,⟨(R u49 Z2543 49),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R (R Z7552 u24 24) u88 88) u108 108),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4640 u103 103) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1540 86),Z5886,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7073,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3572,(R Z7725 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4858 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6236,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z3024 63),Z7221,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,(R Z5109 u90 90),Z960,Z960⟩,⟨(R Z2105 u42 42),Z6328,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3085,Z7259,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z238 65),Z4168,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1239,(R Z5506 u120 120),Z1239,Z1239⟩,⟨(R u106 Z2380 106),(R Z6536 u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3221,Z7478,Z3221,Z3221⟩⟩,⟨⟨(R u106 Z492 106),Z4462,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u20 Z1409 20),(R (R Z5683 u103 103) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2608 49),(R Z6907 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3397,Z7577,Z3397,Z3397⟩⟩,⟨⟨Z709,(R Z4724 u120 120),Z709,Z709⟩,⟨Z1645,Z6036,Z1645,Z1645⟩,⟨Z2870,Z7106,Z2870,Z2870⟩,⟨Z3632,Z7775,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z986 20),Z5143,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z6378 u24 24) u88 88),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R Z3118 u108 108),(R (R (R Z7310 u24 24) u88 88) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4337 u103 103),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1291,(R Z5531 u90 90),Z1291,Z1291⟩,⟨Z2477,Z6608,Z2477,Z2477⟩,⟨(R u127 Z3250 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4512,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,(R Z5743 u112 112),Z1479,Z1479⟩,⟨(R u20 Z2665 20),Z6973,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3462,(R Z7646 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z738 15),(R Z4802 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6118,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2943 113),Z7173,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4000 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1107 86),(R Z5191 u120 120),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2240 u108 108),(R (R Z6400 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7338 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4377 u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1307,(R (R Z5574 u90 90) u120 120),Z1307,Z1307⟩,⟨(R u113 Z2530 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4544 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1506,(R Z5837 u103 103),Z1506,Z1506⟩,⟨(R u113 Z2732 113),Z7041,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3524,(R Z7688 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z757 79),(R Z4836 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z6180 u24 24) u88 88),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2989 u42 42),(R (R (R Z7205 u24 24) u88 88) u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4042 u72 72),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1129,Z5453,Z1129,Z1129⟩,⟨Z2327,Z6460,Z2327,Z2327⟩,⟨Z3196,(R (R (R Z7401 u24 24) u88 88) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z440 65),(R Z4415 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,Z5607,Z1375,Z1375⟩,⟨(R u49 Z2547 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3322,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z671,Z4676,Z671,Z671⟩,⟨(R Z1549 u90 90),Z5918,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z7083 u24 24) u88 88),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3578,Z7732,Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4897 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1959 102),Z6248,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3036 63),Z7227,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z965 u84 84),(R Z5113 u90 90),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2112 106),Z6348,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3091,Z7282,Z3091,Z3091⟩⟩,⟨⟨Z249,(R Z4176 u112 112),Z249,Z249⟩,⟨Z1259,(R Z5510 u90 90),Z1259,Z1259⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6549 u98 98) u108 108),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3227,(R (R Z7489 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u106 Z503 106),Z4470,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u76 Z1430 76),(R Z5705 u120 120),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2623 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3415,(R Z7588 u98 98),Z3415,Z3415⟩⟩,⟨⟨Z718,Z4731,Z718,Z718⟩,⟨Z1655,(R Z6064 u98 98),Z1655,Z1655⟩,⟨(R (R Z2885 u24 24) u40 40),Z7119,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3639,Z7807,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5147,Z1023,Z1023⟩,⟨Z2192,(R (R Z6386 u24 24) u88 88),Z2192,Z2192⟩,⟨(R Z3122 u108 108),(R (R Z7316 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),Z4346,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1295,(R (R Z5538 u90 90) u112 112),Z1295,Z1295⟩,⟨(R u49 Z2510 49),(R Z6656 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4524 u103 103),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1483,(R (R Z5747 u112 112) u120 120),Z1483,Z1483⟩,⟨(R (R Z2695 u84 84) u120 120),Z6986,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3488,Z7661,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z744 79),(R Z4812 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z6132 u98 98),Z1765,Z1765⟩,⟨(R u113 Z2953 113),Z7177,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4007 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1111 86),(R Z5426 u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z6410 u98 98),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3163 127),(R Z7348 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4392 u90 90) u103 103),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1311,(R (R Z5578 u90 90) u120 120),Z1311,Z1311⟩,⟨(R u113 Z2534 113),Z6753,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4548,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1513,(R (R Z5863 u112 112) u120 120),Z1513,Z1513⟩,⟨(R u113 Z2743 113),Z7047,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,Z7704,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4846 u72 72) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,(R Z6196 u98 98),Z1886,Z1886⟩,⟨(R u106 Z2994 106),(R (R (R Z7210 u24 24) u88 88) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4130,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1154 u24 24),Z5463,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2342,Z6480,Z2342,Z2342⟩,⟨Z3200,(R (R Z7408 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z449 65),Z4422,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1389,(R Z5640 u120 120),Z1389,Z1389⟩,⟨(R u49 Z2551 49),(R Z6819 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R (R Z7561 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z682,Z4692,Z682,Z682⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5976 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2806,(R (R Z7089 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3593,(R Z7740 u98 98),Z3593,Z3593⟩⟩,⟨⟨Z864,(R (R Z4902 u72 72) u120 120),Z864,Z864⟩,⟨(R u102 Z1970 102),Z6264,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3050 127),Z7237,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3831,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R Z5099 u120 120),Z917,Z917⟩,⟨(R Z2001 u40 40),Z6292,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3062 127),Z7247,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4140,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),(R Z5496 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2348,Z6500,Z2348,Z2348⟩,⟨Z3210,Z7428,Z3210,Z3210⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4448,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1395,(R Z5650 u120 120),Z1395,Z1395⟩,⟨(R u113 Z2574 113),Z6882,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3375,(R (R Z7566 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z691,Z4704,Z691,Z691⟩,⟨Z1606,Z6000,Z1606,Z1606⟩,⟨(R u63 Z2823 63),(R (R Z7094 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3614,(R (R Z7759 u98 98) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z973 20),Z5127,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u106 Z2168 106),(R (R Z6356 u24 24) u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3099,Z7292,Z3099,Z3099⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4188,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1282 u90 90),(R Z5520 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6568 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4496,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1457,(R (R Z5729 u103 103) u120 120),Z1457,Z1457⟩,⟨(R u113 Z2635 113),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3451,Z7622,Z3451,Z3451⟩⟩,⟨⟨Z723,(R Z4762 u72 72),Z723,Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6096,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2926 49),(R (R Z7132 u98 98) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3978 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1051 86),(R Z5184 u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2203,(R (R Z6392 u24 24) u88 88),Z2203,Z2203⟩,⟨(R u63 Z3127 63),Z7321,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4362,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1300,(R (R Z5561 u90 90) u103 103),Z1300,Z1300⟩,⟨(R u49 Z2520 49),(R Z6676 u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3259 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4537 u112 112),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1496,Z5752,Z1496,Z1496⟩,⟨(R u49 Z2707 49),(R Z7004 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R Z7679 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4822 u72 72) u90 90) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),Z6164,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2969,Z7193,Z2969,Z2969⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4028 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1122 86),(R Z5439 u112 112),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2303,(R Z6432 u108 108),Z2303,Z2303⟩,⟨Z3177,(R Z7389 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4408 u90 90) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1361,(R (R Z5583 u90 90) u112 112),Z1361,Z1361⟩,⟨(R u113 Z2540 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3291 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4634 u103 103) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1530,(R (R Z5870 u112 112) u120 120),Z1530,Z1530⟩,⟨Z2755,Z7057,Z2755,Z2755⟩,⟨Z3563,Z7722,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4855 u72 72) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1905 102),Z6220,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u106 Z3008 106),Z7215,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3845,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z925 20),(R Z5103 u90 90),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2096,(R Z6312 u98 98),Z2096,Z2096⟩,⟨Z3074,(R Z7255 u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z232 65),Z4148,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R (R Z5503 u112 112) u120 120),Z1181,Z1181⟩,⟨Z2364,Z6520,Z2364,Z2364⟩,⟨Z3216,(R Z7447 u98 98),Z3216,Z3216⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4456 u112 112),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u20 Z1403 20),(R Z5660 u120 120),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2597 49),Z6892,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3393,Z7572,Z3393,Z3393⟩⟩,⟨⟨Z697,(R Z4716 u112 112),Z697,Z697⟩,⟨(R Z1630 u24 24),Z6024,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2850 127),Z7101,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,(R Z7767 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z980 20),Z5137,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R (R Z6364 u24 24) u88 88) u98 98),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3110,(R (R Z7307 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u86 Z290 86),Z4322,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1287,(R (R Z5528 u90 90) u112 112),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6588,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4504 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,(R Z5740 u120 120),Z1471,Z1471⟩,⟨Z2652,(R (R Z6958 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3456,(R Z7638 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z732 15),(R Z4766 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6112,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2932 49),(R Z7163 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3995 u72 72) u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1058 86),(R Z5188 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2236 u108 108),(R (R Z6396 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3139 63),(R Z7333 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4372 u90 90),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1304,(R (R Z5565 u90 90) u103 103),Z1304,Z1304⟩,⟨(R u113 Z2527 113),Z6696,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4541 u120 120),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1501,(R (R Z5833 u103 103) u112 112),Z1501,Z1501⟩,⟨(R u49 Z2719 49),Z7036,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,Z7685,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z753 79),(R Z4827 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6176,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2983,(R (R Z7202 u24 24) u88 88),Z2983,Z2983⟩,Z3739⟩⟩,⟨⟨⟨Z141,(R (R Z4036 u72 72) u112 112),Z141,Z141⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5450 u112 112),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2315,Z6446,Z2315,Z2315⟩,⟨Z3188,Z7396,Z3188,Z3188⟩⟩,⟨⟨Z429,(R (R Z4412 u90 90) u120 120),Z429,Z429⟩,⟨Z1369,Z5596,Z1369,Z1369⟩,⟨(R u49 Z2544 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,(R (R Z7554 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),(R Z4644 u103 103),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1541 86),(R (R Z5898 u24 24) u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7076,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3574,(R Z7726 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4890 u72 72) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6238 u24 24) u88 88),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z3025 63),(R Z7222 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z5110 u90 90),Z961,Z961⟩,⟨(R Z2107 u42 42),(R Z6332 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3086,Z7264,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z239 65),Z4170,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1242,(R Z5507 u120 120),Z1242,Z1242⟩,⟨(R u106 Z2381 106),(R Z6540 u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3222,(R Z7479 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u76 Z496 76),Z4464,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u20 Z1412 20),Z5700,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2610 49),Z6908,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R Z7583 u108 108),Z3399,Z3399⟩⟩,⟨⟨Z713,(R Z4726 u120 120),Z713,Z713⟩,⟨Z1648,(R (R Z6048 u24 24) u88 88),Z1648,Z1648⟩,⟨(R (R Z2882 u24 24) u40 40),Z7109,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3633,Z7786,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z990 20),(R Z5144 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R Z6380 u24 24) u88 88),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3119,(R (R Z7312 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z300,(R Z4338 u103 103),Z300,Z300⟩,⟨Z1292,(R (R Z5534 u90 90) u103 103),Z1292,Z1292⟩,⟨(R Z2478 u40 40),(R Z6612 u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4521 u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1480,(R Z5744 u120 120),Z1480,Z1480⟩,⟨(R Z2668 u36 36),Z6976,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3464,(R (R Z7647 u98 98) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4809 u72 72) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6120,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4002 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1108 86),Z5192,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2241,Z6402,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z7339,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4378 u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1308,(R Z5575 u90 90),Z1308,Z1308⟩,⟨(R u113 Z2531 113),(R Z6721 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R (R (R (R Z7526 u24 24) u88 88) u98 98) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4545,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1507,Z5855,Z1507,Z1507⟩,⟨(R u113 Z2733 113),Z7042,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3525,(R Z7691 u98 98),Z3525,Z3525⟩⟩,⟨⟨Z758,(R Z4838 u72 72),Z758,Z758⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z6184,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R Z2990 u42 42),(R (R Z7206 u24 24) u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3758⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4044 u72 72),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1142,(R Z5456 u103 103),Z1142,Z1142⟩,⟨Z2328,Z6464,Z2328,Z2328⟩,⟨Z3197,(R (R Z7403 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z441 65),(R Z4416 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,(R Z5626 u103 103),Z1376,Z1376⟩,⟨(R u49 Z2548 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z676,(R Z4680 u112 112),Z676,Z676⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5964,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2796 102),(R (R Z7084 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3579,(R Z7733 u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4899 u72 72) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6252,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z3037 63),Z7232,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z5114 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2113 106),(R (R Z6349 u24 24) u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3092,(R Z7283 u108 108),Z3092,Z3092⟩⟩,⟨⟨Z258,(R Z4178 u120 120),Z258,Z258⟩,⟨Z1260,(R (R Z5513 u90 90) u103 103),Z1260,Z1260⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6552 u98 98) u108 108),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3228,(R (R Z7490 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨Z512,Z4472,Z512,Z512⟩,⟨(R u76 Z1439 76),Z5707,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2624 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R Z7591 u98 98),Z3417,Z3417⟩⟩,⟨⟨Z719,Z4732,Z719,Z719⟩,⟨(R Z1656 u88 88),Z6080,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2912,(R Z7123 u108 108),Z2912,Z2912⟩,⟨Z3641,(R Z7811 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1044 u22 22),(R Z5170 u103 103),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2193,(R (R Z6388 u24 24) u88 88),Z2193,Z2193⟩,⟨(R Z3123 u108 108),(R (R Z7317 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),Z4350,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1296,(R (R Z5539 u90 90) u120 120),Z1296,Z1296⟩,⟨(R u49 Z2511 49),Z6660,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4530,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1490,(R Z5748 u112 112),Z1490,Z1490⟩,⟨Z2700,Z6990,Z2700,Z2700⟩,⟨Z3491,(R Z7662 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4814 u72 72) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1782,Z6136,Z1782,Z1782⟩,⟨(R u113 Z2955 113),(R Z7183 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4008 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1112 86),(R (R Z5427 u90 90) u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6412 u98 98),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u127 Z3164 127),Z7350,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,(R Z4400 u90 90),Z406,Z406⟩,⟨Z1341,(R Z5579 u90 90),Z1341,Z1341⟩,⟨(R u113 Z2535 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4550,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1516,(R Z5864 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2744 113),(R Z7048 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,Z7706,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z766 15),(R Z4847 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),Z6200,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u106 Z2997 106),(R (R Z7211 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4132,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,(R Z5482 u103 103),Z1167,Z1167⟩,⟨Z2343,Z6488,Z2343,Z2343⟩,⟨Z3201,(R (R Z7409 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z450 65),Z4424,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1390,Z5645,Z1390,Z1390⟩,⟨(R u113 Z2568 113),Z6836,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3347,(R (R Z7562 u24 24) u88 88),Z3347,Z3347⟩⟩,⟨⟨Z685,(R Z4694 u112 112),Z685,Z685⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5980,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2808 63),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3594,(R Z7742 u98 98),Z3594,Z3594⟩⟩,⟨⟨(R u20 Z878 20),(R Z4903 u72 72),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6272,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z3051 127),Z7239,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29525 ok29525)
