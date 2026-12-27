import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s28004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 85837127663781805736280084) (lf 109962840309806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 134148203995172) (lf 1564859) (lf 1564859)) (node (lf 16712016103) (lf 8560117989505461846028) (lf 16712016103) (lf 16712016103))) (node (node (lf 9740205143287027277828) (lf 3506539) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 10773348923200854310916) (lf 16912449612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979623499) (lf 882810542673657912) (lf 58829979623499) (lf 58829979623499)) (node (lf 13724936101522781798452) (lf 846758099980615700) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 18143082815497) (lf 83567984345112) (lf 18143082815497) (lf 18143082815497)) (node (lf 92487031319406406334308386) (lf 1004400582565707784) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 47834326425623) (lf 1044957722653294666) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 134148203970596) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893331) (lf 900805692481929244) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925158) (lf 81370236092436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922204) (lf 7231952413996934955016) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3326217) (lf 9002893914660080746552) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3244363) (lf 1335435) (lf 1335435)) (node (lf 846764701413179532) (lf 119858847760436) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11953940561512599404548) (lf 105014501277734) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943787) (lf 909804096717406220) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 1908903) (lf 8043708267617806041160) (lf 1908903) (lf 1908903)) (node (lf 51132458688525) (lf 891817742196850748) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986667575) (lf 801731996492808228) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 109961363914776) (lf 1319057) (lf 1319057)) (node (lf 31339638579221) (lf 74773166784520) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843401) (lf 134153237332060) (lf 1843401) (lf 1843401)) (node (lf 1056887) (lf 7453313361573549899818) (lf 1056887) (lf 1056887))) (node (node (lf 31338296188937) (lf 819750793317302316) (lf 31338296188937) (lf 31338296188937)) (node (lf 1116994424628740248) (lf 1004410478975811604) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 942115) (lf 7748542312855034740744) (lf 942115) (lf 942115)) (node (lf 3375385) (lf 882808887232200764) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 13221568645) (lf 13221568645)) (node (lf 1269911) (lf 113261912113206) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 945860936517435434) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 909808493555646484) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217707533) (lf 1134990677302861848) (lf 42334217707533) (lf 42334217707533)) (node (lf 837765199679471754) (lf 9150566962934502342742) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15101190345) (lf 945863686705791044) (lf 15101190345) (lf 15101190345)) (node (lf 13872528070710259515448) (lf 97862709297188) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013756563) (lf 8265123213309972791320) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299797) (lf 860280996711710732) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 8559919828922833928200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 909820589391822890) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 981884780365135916) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 1098983322371915796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 747674506507878412) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 1044942872669552708) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3342685) (lf 11208302727) (lf 11208302727)) (node (lf 6509830161) (lf 136351925076026) (lf 6509830161) (lf 6509830161)) (node (lf 110514274869385) (lf 1004411580500721714) (lf 110514274869385) (lf 110514274869385)) (node (lf 7718199347) (lf 7231925398996240449556) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 100065222246416) (lf 5301739535) (lf 5301739535)) (node (lf 11142112669538808283150) (lf 122609640030271) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14698602707) (lf 1004418178912763974) (lf 14698602707) (lf 14698602707)) (node (lf 17249018041) (lf 891820483057057828) (lf 17249018041) (lf 17249018041))) (node (node (lf 86321931657349) (lf 8264952078723155656732) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675520925844) (lf 909804096918732812) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12839492374438441861196) (lf 891787497707962376) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 141304157634784) (lf 9002902918560800620594) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 15944730714125) (lf 1008916274136809516) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658900734477227950124) (lf 108864469516324) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7047274535) (lf 6789167508031340363788) (lf 7047274535) (lf 7047274535)) (lf 3408175)))) (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (node (lf 86322065875085) (lf 123156980039726) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 1004400584578973734) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 7748479264659274694668) (lf 1925227) (lf 1925227))) (node (node (lf 13490004101) (lf 3441009) (lf 13490004101) (lf 13490004101)) (node (lf 30239724199943) (lf 123159664394326) (lf 30239724199943) (lf 30239724199943)) (node (lf 99739700883462732043010058) (lf 1004411580903374904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104933028069) (lf 7748524305053594992660) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971768328) (lf 95667712540696) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 100617462112403) (lf 1004406080123928584) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430134471) (lf 115461539463250) (lf 14430134471) (lf 14430134471)) (node (lf 70926889558109) (lf 7453250308979743342630) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14429642899) (lf 981870486714155036) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 860280997248581652) (lf 1515577) (lf 1515577)) (node (lf 2105569) (lf 7231970428395444469768) (lf 2105569) (lf 2105569)) (node (lf 3293453) (lf 9002902921859335503928) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 221207) (lf 138550545711156) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 1098983323579875366) (lf 1630279) (lf 1630279)) (node (lf 16913350884) (lf 8560235083095773691916) (lf 16913350884) (lf 16913350884))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 1908921) (lf 9150566955237920948296) (lf 1908921) (lf 1908921)) (node (lf 1495245658989821964) (lf 1004418178241675324) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 16712130743) (lf 91265639432228) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 119856968712216) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299827) (lf 1098953083654234120) (lf 64325524299827) (lf 64325524299827)) (node (lf 1646745) (lf 1099005860212703327) (lf 1646745) (lf 1646745)) (node (lf 1007711) (lf 9002839863767970807850) (lf 1007711) (lf 1007711))) (node (node (lf 84122774184073) (lf 1116988373152940076) (lf 84122774184073) (lf 84122774184073)) (node (lf 32439015923739) (lf 909832138022010900) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 945830694713180168) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 8560181066288524214332) (lf 3490073) (lf 3490073)))) (node (node (node (lf 882786900221427845) (lf 3424599) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1237135) (lf 12214730806) (lf 1237135) (lf 1237135)) (node (lf 8486430125394151096454) (lf 1044928579018416170) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1076488969238724782) (lf 1098959680723779604) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81000834017446539126980612) (lf 98960543219756) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695749628042) (lf 9298167939321234718810) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15034073288) (lf 107758515617860) (lf 15034073288) (lf 15034073288)) (node (lf 136905775554745) (lf 882806686598234148) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 29138736029715) (lf 10469343260) (lf 29138736029715) (lf 29138736029715)) (node (lf 134702591025331) (lf 860288693293219852) (lf 134702591025331) (lf 134702591025331)) (node (lf 1126021967331868826) (lf 6567707497755597504520) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1958111) (lf 8560235099588448108586) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 102262098051116) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 105014769303588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 882782497342259212) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 9002956972751445442630) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 10805780625) (lf 13422395464) (lf 10805780625) (lf 10805780625)) (node (lf 15638012103) (lf 1004418177570586674) (lf 15638012103) (lf 15638012103)) (node (lf 16443662515) (lf 9002812830075578630164) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 702645107706527768) (lf 5301985295) (lf 5301985295)) (node (lf 11745452175) (lf 860264503768612872) (lf 11745452175) (lf 11745452175)) (node (lf 2007251) (lf 1044943978019749958) (lf 2007251) (lf 2007251)) (node (lf 8389615707) (lf 1098986069003108388) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312389) (lf 7379517370382741323804) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 1004418175020449804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441746460) (lf 1098953083654012936) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3219847) (lf 1098976173398655026) (lf 3219847) (lf 3219847))) (node (node (lf 51129237069837) (lf 119852807847980) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021021) (lf 111057050353700) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257863) (lf 765688908641288204) (lf 15638257863) (lf 15638257863)) (lf 3227955)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 103914654638229) (lf 900815588086579246) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 1004406082137194534) (lf 1630403) (lf 1630403)) (node (lf 8255266859) (lf 7305793435686459179020) (lf 8255266859) (lf 8255266859))) (node (node (lf 1138699) (lf 3539313) (lf 1138699) (lf 1138699)) (node (lf 10847144912192639614982) (lf 136354475212896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416439435) (lf 101161445851192) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712114357) (lf 909808494763917332) (lf 16712114357) (lf 16712114357))) (node (node (lf 1187983) (lf 8043591147639215128600) (lf 1187983) (lf 1187983)) (node (lf 6863008549520194945170) (lf 891817738707189768) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430036119) (lf 1044950569250971730) (lf 14430036119) (lf 14430036119)) (node (lf 14020102025498824769596) (lf 7453367402570055188518) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 7896026202252887867526) (lf 8043708243428550230044) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279119897) (lf 1004400583371014164) (lf 66524279119897) (lf 66524279119897)) (node (lf 942181) (lf 846751502910849032) (lf 942181) (lf 942181)) (node (lf 3440913) (lf 945857082992246840) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 1409392645) (lf 1409392645)) (node (lf 778263) (lf 981883680853688372) (lf 778263) (lf 778263)) (node (lf 56630687883271) (lf 860288695306485802) (lf 56630687883271) (lf 56630687883271)) (node (lf 16913350884) (lf 9003056020057410568204) (lf 16913350884) (lf 16913350884))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 1400875) (lf 1008923970718318668) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 1044957721713770556) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9150697582724241866934) (lf 909820588183601188) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570256915) (lf 138548666662936) (lf 5570256915) (lf 5570256915)) (node (lf 33538930286629) (lf 860268902083624972) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117015867253129368) (lf 6272523563778688778248) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2105595) (lf 9002857878166480322602) (lf 2105595) (lf 2105595))) (node (node (lf 88520954912905) (lf 900818886352863276) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399648923) (lf 1004418175557320724) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 6124985642184786214924) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 9002920938456868274236) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 1826959) (lf 8043708257722201391158) (lf 1826959) (lf 1826959)) (node (lf 57729259987013) (lf 1099000916034355242) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200723048) (lf 6567806583544469602324) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 702640716170477700) (lf 12080930868) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538124849165) (lf 14965792804) (lf 33538124849165) (lf 33538124849165)) (node (lf 123159128375440) (lf 1044957722250641476) (lf 123159128375440) (lf 123159128375440)) (node (lf 141303956283625) (lf 101161244229668) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182836931263069331474) (lf 6715398554930970476572) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 103916265447573) (lf 1004406080392364044) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057755) (lf 7453151213295266594824) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 7231970451485188653106) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698127515) (lf 14362001452) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860085) (lf 101159298072612) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241477) (lf 1044912086343516172) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 9002956974950468698186) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 319523) (lf 13422690376) (lf 319523) (lf 319523)) (node (lf 13490495625) (lf 1044932977064927282) (lf 13490495625) (lf 13490495625)) (node (lf 16846315699) (lf 7453313349478921994260) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 7600761203478323494936) (lf 13892722831) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 1004384089891045384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443400341) (lf 1098987168514957382) (lf 16443400341) (lf 16443400341)) (node (lf 16980599027) (lf 1098987168514752548) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 122604942491660) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 7231889363602151653384) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 846777891189915704) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477261) (lf 1008919572671741996) (lf 33537319477261) (lf 33537319477261)) (node (lf 1135011022429913244) (lf 122609640030244) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577781959) (lf 7748434228663000907788) (lf 16577781959) (lf 16577781959)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1138823) (lf 1138823)) (node (lf 720662262378037388) (lf 109963242962996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940561512800755778) (lf 1004411579695415334) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 2056427) (lf 7748524300655548481548) (lf 2056427) (lf 2056427))) (node (node (lf 2885804043) (lf 3309941) (lf 2885804043) (lf 2885804043)) (node (lf 15503646887) (lf 927851479636213832) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173196812426) (lf 1098983324787834936) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9298276040563618513076) (lf 1044916484390486036) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10805715085) (lf 9297969744653746339864) (lf 10805715085) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 1004413776705437704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761481) (lf 1099000918718709842) (lf 1761481) (lf 1761481)) (node (lf 17249050813) (lf 9002812842170206535722) (lf 17249050813) (lf 17249050813))) (node (node (lf 31337759301641) (lf 9150566931048665137180) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 846758100181942292) (lf 12416639129) (lf 12416639129)) (node (lf 843811) (lf 9002893888271801679880) (lf 843811) (lf 843811)) (node (lf 3195157) (lf 9003056044246666379320) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 4630683653) (lf 4630683653)) (node (lf 1319063) (lf 8265123228703135580212) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 1004410480452206634) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211047) (lf 828743699055018004) (lf 7584211047) (lf 7584211047))) (node (node (lf 42333143932939) (lf 3441023) (lf 42333143932939) (lf 42333143932939)) (node (lf 90068884478223274941366282) (lf 8265105228598277226574) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197967) (lf 1004411581708681284) (lf 13893197967) (lf 13893197967)) (node (lf 66528440295481) (lf 828760191729549348) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013707411) (lf 981868287690899480) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 76972189581324) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626206978123) (lf 7305541231908302716936) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105535) (lf 9002893906963499352106) (lf 2105535) (lf 2105535))) (node (node (lf 12416393365) (lf 1008905279020367916) (lf 12416393365) (lf 12416393365)) (node (lf 102816351084699) (lf 122605479362580) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 7748299120674179547148) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 1098981670956793916) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764917767) (lf 3539291) (lf 4764917767) (lf 4764917767)) (node (lf 2214830097) (lf 113262180548666) (lf 2214830097) (lf 2214830097)) (node (lf 1477237857281687620) (lf 882810542271004722) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7852679219) (lf 765693306687799316) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771370446980) (lf 9664036880) (lf 85771370446980) (lf 85771370446980)) (node (lf 1351112876580175884) (lf 122608700391487) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 12470512453668972421186) (lf 909835989198389318) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905641238713) (lf 909830483788398628) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86321931657363) (lf 7379508363183486566428) (lf 86321931657363) (lf 86321931657363)) (node (lf 846777897163571348) (lf 891817738975625228) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 68725987057741) (lf 801715503818375176) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034785) (lf 7305793456577180106802) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 16643981356) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 122608163455012) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 6936723446222775697420) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 1098993765584699474) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400995) (lf 14630469708) (lf 1400995) (lf 1400995)) (node (lf 1646729) (lf 1098976173398679602) (lf 1646729) (lf 1646729)) (node (lf 68727597867061) (lf 7231970434992514236436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 9150287705672744402968) (lf 13892706439) (lf 13892706439)) (node (lf 32439284441139) (lf 1004393985495842824) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443285653) (lf 111063492952138) (lf 16443285653) (lf 16443285653)) (node (lf 16846315739) (lf 1098989367538040868) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691175955) (lf 123155772080156) (lf 3691175955) (lf 3691175955)) (node (lf 135801968418983) (lf 1098983321835044876) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 9002776794681489833992) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 7453367412465659838520) (lf 3178761) (lf 3178761))) (node (node (lf 51131384569877) (lf 1135026961187029036) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564735) (lf 127556167467044) (lf 1564735) (lf 1564735)) (node (lf 66527500755017) (lf 7305739392490930634764) (lf 66527500755017) (lf 66527500755017)) (lf 3277117))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 85837127663781805736280076) (lf 11677564974) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 134155384815652) (lf 1564855) (lf 1564855)) (node (lf 16712016101) (lf 9002839847275296391180) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731907719) (lf 3285391) (lf 9731907719) (lf 9731907719)) (node (lf 10773348927598900822020) (lf 119860592590926) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829979639883) (lf 882806688410271800) (lf 58829979639883) (lf 58829979639883)) (node (lf 13724936103172250566708) (lf 8560136008302017871892) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1224988445433233416) (lf 981868287690637336) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 92487031301390908245950482) (lf 860288693024784392) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672326) (lf 1098989372571549770) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2072701) (lf 1099005860212703268) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 8043681221830785957916) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 122605478903828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348640) (lf 7305739390291907379208) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178765) (lf 7748524324844804292664) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (node (lf 270363) (lf 123157382692916) (lf 270363) (lf 270363)) (node (lf 13490495621) (lf 122606687322150) (lf 13490495621) (lf 13490495621)) (node (lf 16846250187) (lf 8560199054298754662412) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 12416508041) (lf 8043744296414825070664) (lf 12416508041) (lf 12416508041)) (node (lf 51132458639373) (lf 1004411581171810364) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130803) (lf 828753594659684388) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 10201169944) (lf 1204243) (lf 1204243)) (node (lf 64325255864371) (lf 122604674056200) (lf 64325255864371) (lf 64325255864371)) (node (lf 2040033) (lf 134148203995228) (lf 2040033) (lf 2040033)) (node (lf 1056879) (lf 7748461266753439596586) (lf 1056879) (lf 1056879))) (node (node (lf 10330320810210796666888) (lf 837765192095219756) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1531963) (lf 891817739512496148) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 909801897694150664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408153) (lf 8560172059089269456956) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 10000375941) (lf 10000375941)) (node (lf 1269903) (lf 117659958689846) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 105014769713194) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943823) (lf 945837291111481364) (lf 16040943823) (lf 16040943823))) (node (node (lf 42334217805837) (lf 1134990677303123992) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944579064422562) (lf 9298140915524447191126) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893181585) (lf 945863680263340100) (lf 13893181585) (lf 13893181585)) (node (lf 13872528070710259417144) (lf 1044932977064558628) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161240211) (lf 9150566928849641881624) (lf 14161240211) (lf 14161240211)) (node (lf 64324987297813) (lf 765688908842614796) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 9002641686692668473352) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 8560199070791429079082) (lf 2023663) (lf 2023663))) (node (node (lf 1946378251) (lf 1116992771199516716) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 1099000914557960212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 801717702841630732) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 1098986069003305028) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 10805813401) (lf 138550948364346) (lf 10805813401) (lf 10805813401)) (node (lf 1646791) (lf 909832140035276850) (lf 1646791) (lf 1646791)) (node (lf 16577896691) (lf 7305712375291212873748) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 136349106503696) (lf 5301723147) (lf 5301723147)) (node (lf 11142328850567594852366) (lf 14966030399) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698569875) (lf 108864469696582) (lf 14698569875) (lf 14698569875)) (node (lf 16712016057) (lf 909834881834975268) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537345173) (lf 9297969746852769595420) (lf 10537345173) (lf 10537345173)) (node (lf 1499191) (lf 1004413776973873164) (lf 1499191) (lf 1499191)) (node (lf 12839366271999406604316) (lf 909801896485879816) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3162371) (lf 9002920932959310135346) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025429) (lf 1117002666804314156) (lf 33537051025429) (lf 33537051025429)) (node (lf 11658900734477227950108) (lf 108858027065380) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6912794663) (lf 7231889365801174908940) (lf 6912794663) (lf 6912794663)) (lf 3506479)))) (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 103914386186389) (lf 11677859886) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 860288695038050342) (lf 614467) (lf 614467)) (node (lf 7449960523) (lf 846753701934104588) (lf 7449960523) (lf 7449960523))) (node (node (lf 10268844169) (lf 3457393) (lf 10268844169) (lf 10268844169)) (node (lf 56628540203047) (lf 136353804124246) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 945860937456959544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980582645) (lf 891794096254402580) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956877) (lf 6862999526919656341528) (lf 9731956877) (lf 9731956877)) (node (lf 102816619585683) (lf 882810539452432392) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577650899) (lf 115455097012306) (lf 16577650899) (lf 16577650899)) (node (lf 68727329235005) (lf 9002812839971183280166) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 1008892084881031196) (lf 12282159239) (lf 12282159239)) (node (lf 31339772813337) (lf 765693306889125908) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843361) (lf 7305757404690416893960) (lf 1843361) (lf 1843361)) (node (lf 3326221) (lf 7748542339243313807416) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 221199) (lf 900818886621462580) (lf 221199) (lf 221199)) (node (lf 47834058006599) (lf 1099000915765919782) (lf 47834058006599) (lf 47834058006599)) (node (lf 16913350884) (lf 9002956940865608237068) (lf 16913350884) (lf 16913350884))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 1908873) (lf 1008916275210747976) (lf 1908873) (lf 1908873)) (node (lf 1695823) (lf 105015977672764) (lf 1695823) (lf 1695823)) (node (lf 16577880247) (lf 801734195516096548) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 123155503644696) (lf 5570207763) (lf 5570207763)) (node (lf 29140480991253) (lf 1098983321566609416) (lf 29140480991253) (lf 29140480991253)) (node (lf 2039961) (lf 1099005867393450088) (lf 2039961) (lf 2039961)) (node (lf 974959) (lf 7231970447087142141994) (lf 974959) (lf 974959))) (node (node (lf 10268893333) (lf 819754091852234796) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 909808494965243924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 1098953083654471688) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 7748542341442337062972) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3473751) (lf 1105927) (lf 1105927)) (node (lf 1564823) (lf 136351656640566) (lf 1564823) (lf 1564823)) (node (lf 8486466154191170060422) (lf 1044957720505810986) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657395039200723048) (lf 6936723450620822208532) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 81000834017453136196747268) (lf 100060054863916) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538124898341) (lf 105012488036360) (lf 33538124898341) (lf 33538124898341)) (node (lf 123159128375440) (lf 122608700588100) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712130793) (lf 891813885987192868) (lf 16712130793) (lf 16712130793))) (node (node (lf 29139004497941) (lf 900805692213264412) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995733) (lf 828739303625916428) (lf 103915996995733) (lf 103915996995733)) (node (lf 1126021967331803290) (lf 6789068426640514777096) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1958079) (lf 1098971775352143914) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 13422362668) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 122606955348004) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 909804095509135372) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 1098987168514932806) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 13355901063) (lf 13355901063)) (node (lf 15100813457) (lf 113263120072776) (lf 15100813457) (lf 15100813457)) (node (lf 13490512009) (lf 105015306584114) (lf 13490512009) (lf 13490512009)) (node (lf 16577880275) (lf 6936804515414115024916) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 6641530511643681980440) (lf 9731956875) (lf 9731956875)) (node (lf 16040452267) (lf 630578720997998600) (lf 16040452267) (lf 16040452267)) (node (lf 1728661) (lf 1044943972181205062) (lf 1728661) (lf 1728661)) (node (lf 8389615675) (lf 945864778902454308) (lf 8389615675) (lf 8389615675))) (node (node (lf 12147990677) (lf 819740901605031964) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 76971988475916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 9002758780282980319240) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 9003056040948131495986) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 123151745384492) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100905971869) (lf 122609103093796) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638257831) (lf 8560054939110678544396) (lf 15638257831) (lf 15638257831)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 103914654638221) (lf 6863008549512073887796) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 882810541465698342) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 7748515293456293724172) (lf 7181262891) (lf 7181262891))) (node (node (lf 1812045835) (lf 3178869) (lf 1812045835) (lf 1812045835)) (node (lf 12282355879) (lf 138553498501216) (lf 12282355879) (lf 12282355879)) (node (lf 1053962173398212802) (lf 122607895281720) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980549861) (lf 8560199058696801173524) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940489) (lf 8264952076524132401176) (lf 9731940489) (lf 9731940489)) (node (lf 8929061901273753084066) (lf 1004411577682149384) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16577650839) (lf 1044957723190165586) (lf 16577650839) (lf 16577650839)) (node (lf 16980599029) (lf 882796792604295206) (lf 16980599029) (lf 16980599029))) (node (node (lf 1253401) (lf 8043744272225569259548) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 860288693830090772) (lf 12416639157) (lf 12416639157)) (node (lf 876647) (lf 8560136001704948105224) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 9002956965054864048184) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 2483134469) (lf 2483134469)) (node (lf 778255) (lf 1008905279020564532) (lf 778255) (lf 778255)) (node (lf 98531217821735768226848834) (lf 1004403883382341674) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2064612) (lf 747678904554389524) (lf 2064612) (lf 2064612))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32438747504683) (lf 1008926169741606988) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339913230) (lf 1098983325056270396) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2039929) (lf 93464662720548) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 7896107267041817853976) (lf 5570453523) (lf 5570453523)) (node (lf 33538930286613) (lf 666609717040283660) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 6789032397843495747592) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 7305793452179133595690) (lf 2105591) (lf 2105591))) (node (node (lf 10805780629) (lf 927840484519739436) (lf 10805780629) (lf 10805780629)) (node (lf 138001394393267) (lf 81370034987028) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 6789068428839538032652) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 945859282015502396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 8191210140627507527822) (lf 8265123229802647207990) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 40136939708425) (lf 860288695843356722) (lf 40136939708425) (lf 40136939708425)) (node (lf 202318730371176) (lf 6789167512429386874900) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 702640716170477700) (lf 83572547584016) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1351112876580225060) (lf 12818571300) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 15034024080) (lf 1098986074036666436) (lf 15034024080) (lf 15034024080)) (node (lf 17249018101) (lf 1044936275599491108) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182836929063844724740) (lf 95667980976156) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702859493557) (lf 882810539720867852) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332555816989) (lf 666607517815701512) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 7453331380370105925682) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627475) (lf 14630469676) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 105015708942372) (lf 33539064438813) (lf 33539064438813)) (node (lf 2007269) (lf 1098955282677268492) (lf 2007269) (lf 2007269)) (node (lf 3195179) (lf 1044946171204436042) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 13745036271623) (lf 13745036271623)) (node (lf 352291) (lf 136352864600136) (lf 352291) (lf 352291)) (node (lf 15638012101) (lf 1044957721042681906) (lf 15638012101) (lf 15638012101)) (node (lf 16309182643) (lf 828743701471100948) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 8043483061248158040088) (lf 11745222795) (lf 11745222795)) (node (lf 1433745) (lf 105012487553032) (lf 1433745) (lf 1433745)) (node (lf 2007237) (lf 1099000917913403462) (lf 2007237) (lf 2007237)) (node (lf 16980599019) (lf 945866977925742628) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910035) (lf 10469605404) (lf 1677910035) (lf 1677910035)) (node (lf 135802102669479) (lf 1044940126306500620) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 7305676339897124077576) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 8560136028093227171896) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521677) (lf 1117005965339246636) (lf 51129505521677) (lf 51129505521677)) (node (lf 138551150198940) (lf 12818546724) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781927) (lf 9002812825677532119052) (lf 16577781927) (lf 16577781927)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 846764701413228692) (lf 12080218164) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11953832472922519257092) (lf 1004413778718703654) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925323) (lf 891789698207891468) (lf 1925323) (lf 1925323))) (node (node (lf 5033287691) (lf 3342709) (lf 5033287691) (lf 5033287691)) (node (lf 8486322024707295297670) (lf 981894675969966152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 1098979471933562936) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 1098959680724238356) (lf 2023543) (lf 2023543))) (node (node (lf 1187981) (lf 100065759117336) (lf 1187981) (lf 1187981)) (node (lf 1482805) (lf 945860934235734024) (lf 1482805) (lf 1482805)) (node (lf 2040023) (lf 127556167467100) (lf 2040023) (lf 2040023)) (node (lf 16980549821) (lf 6936804527508742930474) (lf 16980549821) (lf 16980549821))) (node (node (lf 18143619751945) (lf 1008892085954936860) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 1004406080929234964) (lf 16711622839) (lf 16711622839)) (node (lf 942187) (lf 7453376393276635529224) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 7305793462074738245692) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 4630814725) (lf 4630814725)) (node (lf 1319055) (lf 9298140896832749518900) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 891817740988891178) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 846758097832935444) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217674763) (lf 3473791) (lf 42334217674763) (lf 42334217674763)) (node (lf 90068884532266470469812234) (lf 8265123242996786741326) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 909834889686761540) (lf 16040714439) (lf 16040714439)) (node (lf 70926621122665) (lf 846774590507466788) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161191059) (lf 1134990677303197720) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 122604942032908) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398212635) (lf 7453115184498247565320) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056439) (lf 7453376411968333201450) (lf 2056439) (lf 2056439))) (node (node (lf 10805780617) (lf 98963563118636) (lf 10805780617) (lf 10805780617)) (node (lf 138001260109995) (lf 1044940126843371540) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 666609716838957068) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 9003056046445689634876) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3178845) (lf 4765048839) (lf 4765048839)) (node (lf 6509830173) (lf 117660227125306) (lf 6509830173) (lf 6509830173)) (node (lf 13490512069) (lf 882803389875388466) (lf 13490512069) (lf 13490512069)) (node (lf 7986896979) (lf 9002776801278559600660) (lf 7986896979) (lf 7986896979))) (node (node (lf 85771571798148) (lf 900799095143497744) (lf 85771571798148) (lf 85771571798148)) (node (lf 1433647) (lf 107764958093380) (lf 1433647) (lf 1433647)) (node (lf 12470404365078690807826) (lf 1004413780866187334) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712114361) (lf 103360267517988) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268876947) (lf 810733699934355484) (lf 10268876947) (lf 10268876947)) (node (lf 1098981675520925874) (lf 891789698409218060) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332555702301) (lf 828737101985251336) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657969249) (lf 882803389674061874) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 16912449580) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 107764957872164) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449944167) (lf 7231871351402665394188) (lf 7449944167) (lf 7449944167)) (node (lf 3440941) (lf 1099005860212703324) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466531) (lf 15033172044) (lf 1466531) (lf 1466531)) (node (lf 15638012041) (lf 1099000916571226162) (lf 15638012041) (lf 15638012041)) (node (lf 13724936103172250681444) (lf 7305757411287486660628) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892968591) (lf 9297861658262689251352) (lf 13892968591) (lf 13892968591)) (node (lf 32439150206995) (lf 860280996443275272) (lf 32439150206995) (lf 32439150206995)) (node (lf 134154513055892) (lf 111057050501194) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846315707) (lf 115454895603748) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838659603) (lf 10469900316) (lf 5838659603) (lf 5838659603)) (node (lf 135801968418967) (lf 1098955282677751820) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827023) (lf 801715506637062152) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 7748515317645549535288) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569869) (lf 98967723868206) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 127550328922148) (lf 516155) (lf 516155)) (node (lf 66528037642313) (lf 7453313345080875483148) (lf 66528037642313) (lf 66528037642313)) (lf 3309885))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 85837127663780156267462668) (lf 113261375242286) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 1004396186532397094) (lf 1564847) (lf 1564847)) (node (lf 16712016073) (lf 7231970430594467725324) (lf 16712016073) (lf 16712016073))) (node (node (lf 13490004103) (lf 3375473) (lf 13490004103) (lf 13490004103)) (node (lf 88255274414894044026257412) (lf 123159127523406) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 50033081278475) (lf 1004410481391730744) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104933028083) (lf 9002857866071852417044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224996691971784716) (lf 1008889885857513496) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 92487031319405306755432466) (lf 1004403881100640264) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248672278) (lf 1098989367538212938) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732084829) (lf 6936741474914936373286) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12282175639) (lf 927827290380402716) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 860278798225293332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 8560117987306438590472) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244301) (lf 891813887463702584) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 270351) (lf 12080513076) (lf 270351) (lf 270351)) (node (lf 15369543813) (lf 1044940128051331110) (lf 15369543813) (lf 15369543813)) (node (lf 16846250155) (lf 9002920912068589207564) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 15637733513) (lf 8265105225299742343240) (lf 15637733513) (lf 15637733513)) (node (lf 1495237412451287052) (lf 1004413780195098684) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130791) (lf 846767993437601828) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 113259898847256) (lf 1543675923) (lf 1543675923)) (node (lf 33538661834789) (lf 1044940126038065160) (lf 33538661834789) (lf 33538661834789)) (node (lf 1843353) (lf 134155384815708) (lf 1843353) (lf 1843353)) (node (lf 1056863) (lf 828755796099006506) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598996) (lf 11677319212) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064487979) (lf 891794096455729172) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 8560199052099731406856) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 9002893916859104002108) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 1564827) (lf 119858981978166) (lf 1564827) (lf 1564827)) (node (lf 8486466157489772093634) (lf 122606955757610) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911055) (lf 81370034765844) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 981870486713819164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053937981793255562) (lf 1008926170815397978) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101190289) (lf 1004418178778546244) (lf 15101190289) (lf 15101190289)) (node (lf 136905775554793) (lf 1098976173398310948) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161436819) (lf 9298140881439586730008) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447603) (lf 860285394758287372) (lf 103916265447603) (lf 103916265447603)) (node (lf 138003407790235) (lf 666607514057605128) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023647) (lf 9002920928561263624234) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 12482723884) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 105014500835364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258149) (lf 828739301008506892) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 9003056050843736145988) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 10805813393) (lf 8265069188806141919290) (lf 10805813393) (lf 10805813393)) (node (lf 15638012103) (lf 1004413779524010034) (lf 15638012103) (lf 15638012103)) (node (lf 16846332147) (lf 801722103706828820) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239495) (lf 900799095412162576) (lf 3154239495) (lf 3154239495)) (node (lf 11142328850567594819598) (lf 127558314950719) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 108858027245638) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812360888) (lf 107758314094628) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268876933) (lf 6863008536317934354460) (lf 10268876933) (lf 10268876933)) (node (lf 31339772796967) (lf 945860934504169484) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441861148) (lf 74772964999176) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3187075) (lf 9002956961756329164850) (lf 3187075) (lf 3187075))) (node (node (lf 51129237069845) (lf 113254932774956) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399665309) (lf 122608834625572) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040927463) (lf 7305676342096147333132) (lf 16040927463) (lf 16040927463)) (lf 3162419)))) (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 103914386186381) (lf 136351119769646) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 1004403883113906214) (lf 680003) (lf 680003)) (node (lf 7449960491) (lf 8560136003903971360780) (lf 7449960491) (lf 7449960491))) (node (node (lf 13490135177) (lf 3482023) (lf 13490135177) (lf 13490135177)) (node (lf 10847144912193109418018) (lf 123159932829786) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291233316286277107722) (lf 1004418177973239864) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104933028021) (lf 9002902902068126203924) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956877) (lf 98966247473176) (lf 9731956877) (lf 9731956877)) (node (lf 133603213631667) (lf 882780300131205128) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134423) (lf 122609640112210) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025499227422780) (lf 7231970444888118886438) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14429642887) (lf 1116978477548535836) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136309) (lf 1004396185324437524) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 7453331357280361742344) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 909828285973217336) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 778267) (lf 8265042163909842763828) (lf 778267) (lf 778267)) (node (lf 56630687948871) (lf 860285396771553322) (lf 56630687948871) (lf 56630687948871)) (node (lf 1917156) (lf 1044912086343974924) (lf 1917156) (lf 1917156))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 15637880969) (lf 981897974504865868) (lf 15637880969) (lf 15637880969)) (node (lf 61028197556295) (lf 122608163717180) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781943) (lf 828755793682972708) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 10201464856) (lf 5570224147) (lf 5570224147)) (node (lf 64324987412517) (lf 1098953083654496264) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711950537) (lf 5460866824533992112136) (lf 16711950537) (lf 16711950537)) (node (lf 909407) (lf 846770194608521258) (lf 909407) (lf 909407))) (node (node (lf 10268893321) (lf 837768490630152236) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124558541550600218) (lf 1004413777510744084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 9003056017858387312648) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 909830484996472892) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 1826967) (lf 7896107283534492270646) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 1098983323848310826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 202317723713640) (lf 747678908178284564) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 86321394720907) (lf 102259078152236) (lf 86321394720907) (lf 86321394720907)) (node (lf 24741897609229) (lf 105012756471820) (lf 24741897609229) (lf 24741897609229)) (node (lf 13826064528) (lf 1044942878508122180) (lf 13826064528) (lf 13826064528)) (node (lf 136905775456441) (lf 909828284765110308) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 83417800140907063963435012) (lf 981870486713892892) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460787) (lf 1004403881369075724) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956382669815962) (lf 6936642379230459625480) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 6936804531906789441586) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361547) (lf 622636) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504365) (lf 105015306240036) (lf 33539064504365) (lf 33539064504365)) (node (lf 1908965) (lf 945832893064970252) (lf 1908965) (lf 1908965)) (node (lf 3309863) (lf 9003056051943247773766) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 1008894837687255184) (lf 119860189937736) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1646789) (lf 122607492628530) (lf 1646789) (lf 1646789)) (node (lf 16577880243) (lf 7231952420594004721684) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 6862891440528599253016) (lf 9731956871) (lf 9731956871)) (node (lf 16040452263) (lf 1004379691844468744) (lf 16040452263) (lf 16040452263)) (node (lf 16443400389) (lf 1044957722384859206) (lf 16443400389) (lf 16443400389)) (node (lf 8255266907) (lf 108857825738788) (lf 8255266907) (lf 8255266907))) (node (node (lf 12147925125) (lf 9150404801462079504412) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 105012756447244) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 6789167505832317108232) (lf 794719) (lf 794719)) (node (lf 3260675) (lf 7231970454783723536440) (lf 3260675) (lf 3260675))) (node (node (lf 33537319477269) (lf 7516815404) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916332548252) (lf 115461539381284) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040911047) (lf 6789203536828359393292) (lf 16040911047) (lf 16040911047)) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 103914386137229) (lf 100067638165556) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 1004410480183771174) (lf 1728707) (lf 1728707)) (node (lf 13355992209000575352874) (lf 8560172032700990390284) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 2885787659) (lf 3195253) (lf 2885787659) (lf 2885787659)) (node (lf 11745419399) (lf 16643981424) (lf 11745419399) (lf 11745419399)) (node (lf 981897982089117834) (lf 1044940129259290680) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104664461493) (lf 9002920916466635718676) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731940489) (lf 810731503327019032) (lf 9731940489) (lf 9731940489)) (node (lf 8929043885775664726162) (lf 909832137216704520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 1098993770618060882) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598973) (lf 891803991859052582) (lf 16980598973) (lf 16980598973))) (node (node (lf 13745439023113) (lf 8265123215508996046876) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 846758098034458644) (lf 101717107974297) (lf 101717107974297)) (node (lf 942183) (lf 9002857859474782650376) (lf 942183) (lf 942183)) (node (lf 3522833) (lf 1044936275599786040) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 86441664369572614215221262) (lf 8043708256622689763380) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 860290894329774122) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 765693303332306964) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 1117012562409111628) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 891820491177246788) (lf 13893198023) (lf 13893198023)) (node (lf 66528440393833) (lf 1044928579017981988) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 8265042148516679974936) (lf 10134659219) (lf 10134659219)) (node (lf 64325524332597) (lf 1004384090159480844) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398278219) (lf 6936606350433440595976) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 7453367404769078444074) (lf 2105583) (lf 2105583))) (node (node (lf 101715094446217) (lf 963869282075574316) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399583387) (lf 105013293318164) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 6936642381429482881036) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 8560235109484052758588) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3440987) (lf 2617368583) (lf 2617368583)) (node (lf 1318945) (lf 109963645616186) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 860290894866645042) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990771) (lf 6936741465019331723284) (lf 1990771) (lf 1990771))) (node (node (lf 79174300680324) (lf 6715317483540607893520) (lf 79174300680324) (lf 79174300680324)) (node (lf 1351104630041640972) (lf 122606687084582) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728595) (lf 1098986069003329604) (lf 1728595) (lf 1728595)) (node (lf 141303956283577) (lf 1098979471933243428) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182836931262867980292) (lf 7600842270470639566876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702591025301) (lf 882782499154460684) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398229021) (lf 9002677715489687502856) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067553) (lf 846774592655032370) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111123) (lf 15033172012) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 122607894986788) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876165) (lf 6272640659568023879692) (lf 1876165) (lf 1876165)) (node (lf 3244331) (lf 9003056054142271029322) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852209159) (lf 3309923) (lf 40133852209159) (lf 40133852209159)) (node (lf 417827) (lf 13825065036) (lf 417827) (lf 417827)) (node (lf 13490495625) (lf 1098976173398417458) (lf 13490495625) (lf 13490495625)) (node (lf 2007157) (lf 8560117993903508357140) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 8264843990133075312664) (lf 13892706443) (lf 13892706443)) (node (lf 1425552) (lf 122604673597448) (lf 1425552) (lf 1425552)) (node (lf 1613973) (lf 945866978798223434) (lf 1613973) (lf 1613973)) (node (lf 16980599003) (lf 111056849027108) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 113260167282716) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669463) (lf 1044912086343999500) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843423) (lf 7453250292487068925960) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 9002857885863061717048) (lf 3326211) (lf 3326211))) (node (node (lf 33537050976269) (lf 1117010363385823276) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135011022429913244) (lf 6376095780) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15503777959) (lf 6936804511016068513804) (lf 15503777959) (lf 15503777959)) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 846764701413228684) (lf 113261777895476) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 97926681079912863791333380) (lf 945860936248999974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925291) (lf 8560181039900245147660) (lf 1925291) (lf 1925291))) (node (node (lf 5033385995) (lf 3252619) (lf 5033385995) (lf 5033385995)) (node (lf 1515687) (lf 1008916274136842312) (lf 1515687) (lf 1515687)) (node (lf 51132458688581) (lf 882810542942093372) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147479) (lf 9003056024455457079316) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 7379517368183718068248) (lf 10805715081) (lf 10805715081)) (node (lf 33538930286643) (lf 1004418174752014344) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761433) (lf 127550328922204) (lf 1761433) (lf 1761433)) (node (lf 1153060609606975676) (lf 7231952432688632627242) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 31338296188949) (lf 9150593952646429409308) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416622745) (lf 882810540257738772) (lf 12416622745) (lf 12416622745)) (node (lf 876579) (lf 891787499184635912) (lf 876579) (lf 876579)) (node (lf 3293461) (lf 7453367414664683094076) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3195219) (lf 9463472261) (lf 9463472261)) (node (lf 1564833) (lf 109963377180726) (lf 1564833) (lf 1564833)) (node (lf 118211393167559) (lf 1004411579963850794) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584210991) (lf 882786895388770324) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884532267569981440010) (lf 9150566958536455831630) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893165199) (lf 909834883244310596) (lf 13893165199) (lf 13893165199)) (node (lf 66528306077753) (lf 882803388063301668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 8043708241229526974488) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 860278797688422412) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626072694811) (lf 7748263089678137262088) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056431) (lf 8560181056392919564330) (lf 2056431) (lf 2056431))) (node (node (lf 12416393353) (lf 837769590141796396) (lf 12416393353) (lf 12416393353)) (node (lf 138001260109979) (lf 1044916484390510612) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 8559955859918876213260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 9002902928456405270596) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3244381) (lf 9597689991) (lf 9597689991)) (node (lf 2214797329) (lf 123157785346106) (lf 2214797329) (lf 2214797329)) (node (lf 13490512069) (lf 1004410480989077554) (lf 13490512069) (lf 13490512069)) (node (lf 8255332435) (lf 6789203541226405904404) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140973579) (lf 79169937834000) (lf 1140973579) (lf 1140973579)) (node (lf 25841409253391) (lf 122608834625599) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512451469747699730) (lf 945864786217418822) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17249018089) (lf 1044938474622779428) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537312403) (lf 7896017197248293535772) (lf 10537312403) (lf 10537312403)) (node (lf 1098979476296319124) (lf 1004411577950584844) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057693) (lf 846751500763168776) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050873) (lf 9002893911361545863218) (lf 17249050873) (lf 17249050873))) (node (node (lf 8043618171440365453450) (lf 109956263641132) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 107758515421220) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986815079) (lf 747674510131773452) (lf 7986815079) (lf 7986815079)) (lf 3506477))) (node (node (node (lf 9740205143286557491204) (lf 3309929) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10773132750418740527108) (lf 917580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663051) (lf 860290895269298232) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250681396) (lf 7453331363877431509012) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1187857) (lf 810731499300421656) (lf 1187857) (lf 1187857)) (node (lf 32439284424723) (lf 1004396184519131144) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 122609103241290) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 1044950569250865188) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659591) (lf 136349911810076) (lf 5838659591) (lf 5838659591)) (node (lf 135801968320663) (lf 1099000914021089292) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 9002812823478508863496) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 882806688208945208) (lf 3227913) (lf 3227913))) (node (node (lf 85835946946058649289785356) (lf 100067235512366) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 127558314950692) (lf 516151) (lf 516151)) (node (lf 13282160193960349040712) (lf 7748461250260765179916) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 90119) (lf 90119)) (node (lf 85837127663781805736230924) (lf 117659421818926) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 860285396503117862) (lf 565315) (lf 565315)) (node (lf 1117020816129425608) (lf 7453331359479384997900) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731907717) (lf 3408241) (lf 9731907717) (lf 9731907717)) (node (lf 1368103) (lf 136353267253326) (lf 1368103) (lf 1368103)) (node (lf 58829979607051) (lf 891817741928415288) (lf 58829979607051) (lf 58829979607051)) (node (lf 136905641320629) (lf 9002893894868871446548) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1224996691971784712) (lf 1134990677302935576) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 102816619602099) (lf 860290892048072712) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104422856248573974) (lf 1099000918181838922) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732084797) (lf 7231889380094826070054) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12282159251) (lf 963856087936237596) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1004393986301149204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922144) (lf 9002839845076273135624) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3260685) (lf 8560181064089500958776) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 778273) (lf 136351522422836) (lf 778273) (lf 778273)) (node (lf 1026930679425286276) (lf 1044957720237375526) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772246187) (lf 945832893736435724) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 1515657) (lf 8265123239698251857992) (lf 1515657) (lf 1515657)) (node (lf 1495245658989871116) (lf 945860937725395004) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16712130775) (lf 882796790993436708) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (node (lf 33538661834773) (lf 1044957718224109576) (lf 33538661834773) (lf 33538661834773)) (node (lf 2040009) (lf 1099005865245966440) (lf 2040009) (lf 2040009)) (node (lf 1007727) (lf 8560118005998136262698) (lf 1007727) (lf 1007727))) (node (node (lf 10330428900450345598984) (lf 1008901980485435436) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 67624059232299) (lf 1004411578487455764) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925349) (lf 9002920909869565952008) (lf 1925349) (lf 1925349)) (node (lf 3473689) (lf 891816086486958140) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 1826971) (lf 123157516910646) (lf 1826971) (lf 1826971)) (node (lf 7896134315035445444742) (lf 1044940128319766570) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040714415) (lf 1044916484390027284) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000833945388945089052676) (lf 98959536521251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944578863022218) (lf 9150593986731289870426) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101141137) (lf 107764958068804) (lf 15101141137) (lf 15101141137)) (node (lf 16712130805) (lf 846777889042399268) (lf 16712130805) (lf 16712130805))) (node (node (lf 1220629) (lf 9298167903037351002136) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 1004400582834143244) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331868874) (lf 6272559592575707807752) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2023615) (lf 945849386410852394) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 1008908577555300396) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 122606686879780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 846753699786424332) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 945864779573641286) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 15100813469) (lf 981886980865081402) (lf 15100813469) (lf 15100813469)) (node (lf 13490512009) (lf 945860937054306354) (lf 13490512009) (lf 13490512009)) (node (lf 16443662547) (lf 8560090972305744085012) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723143) (lf 8265123208911926280208) (lf 5301723143) (lf 5301723143)) (node (lf 11745452199) (lf 127556167467103) (lf 11745452199) (lf 11745452199)) (node (lf 1728709) (lf 122608834805830) (lf 1728709) (lf 1728709)) (node (lf 8389615723) (lf 1044942872669356068) (lf 8389615723) (lf 8389615723))) (node (node (lf 12147957909) (lf 100066027552796) (lf 12147957909) (lf 12147957909)) (node (lf 65424633258023) (lf 945832893937762316) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492372788972978204) (lf 1044909887320260616) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3195139) (lf 1044932977064902706) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025421) (lf 117653516156972) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021045) (lf 111063492804644) (lf 139100906021045) (lf 139100906021045)) (node (lf 16577798375) (lf 7453250294686092181516) (lf 16577798375) (lf 16577798375)) (lf 3195187)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521223348365) (lf 138550143057966) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 860290894061338662) (lf 1614019) (lf 1614019)) (node (lf 8255266891) (lf 9002857861673805905932) (lf 8255266891) (lf 8255266891))) (node (node (lf 7379382255801213173892) (lf 3506545) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10847144907794593103878) (lf 15033303136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 105015709237304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905641205941) (lf 7748542319452104507412) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956873) (lf 7600869289869380583448) (lf 9731956873) (lf 9731956873)) (node (lf 133603213598867) (lf 1004410478170505224) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577650887) (lf 1044950575089516626) (lf 16577650887) (lf 16577650887)) (node (lf 14020088513050675216444) (lf 846767995585265702) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14429905047) (lf 7896134290838605381660) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 860285395295158292) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 7748479262460251439112) (lf 876645) (lf 876645)) (node (lf 3408145) (lf 9002920936257845018680) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 4630585349) (lf 4630585349)) (node (lf 188431) (lf 900818889037381684) (lf 188431) (lf 188431)) (node (lf 47834057990151) (lf 828755794152849450) (lf 47834057990151) (lf 47834057990151)) (node (lf 2064618) (lf 1098955282677727244) (lf 2064618) (lf 2064618))) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 127555698213000) (lf 981902372551442508) (lf 127555698213000) (lf 127555698213000)) (node (lf 43435743043599) (lf 1044940129527726140) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577650871) (lf 882798990016725028) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 136349643374616) (lf 3422773267) (lf 3422773267)) (node (lf 64324987412501) (lf 1099000913752653832) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711753881) (lf 630578717038575624) (lf 16711753881) (lf 16711753881)) (node (lf 115457138689183988937637950) (lf 8560136020396645777450) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12416393367) (lf 12080021548) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 945860935041040404) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 666609713080860684) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 8560199080687033729084) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1543577607) (lf 1543577607)) (node (lf 1564815) (lf 1116992771199696950) (lf 1564815) (lf 1564815)) (node (lf 1646665) (lf 1098971775352168490) (lf 1646665) (lf 1646665)) (node (lf 202318730371182) (lf 9002758786880050085908) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 86321394720901) (lf 548908) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538124898317) (lf 122605479125012) (lf 33538124898317) (lf 33538124898317)) (node (lf 15034073232) (lf 1044942872669577284) (lf 15034073232) (lf 15034073232)) (node (lf 16712130745) (lf 945857082320945188) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182728842672787832836) (lf 1008892084880769052) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134702322573461) (lf 860290892316508172) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555817037) (lf 7305577260705321746440) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105473) (lf 9002839868166017318962) (lf 2105473) (lf 2105473))) (node (node (lf 12550643867) (lf 13825065004) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 122607492284452) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 76971988254732) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 8560235117180634153034) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 303139) (lf 123158724870216) (lf 303139) (lf 303139)) (node (lf 15638012101) (lf 1044940128856637490) (lf 15638012101) (lf 15638012101)) (node (lf 16846315731) (lf 7305739396888977145876) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 85772107743256) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971431) (lf 860268901815189512) (lf 131403384971431) (lf 131403384971431)) (node (lf 14161584277) (lf 1098987173548294214) (lf 14161584277) (lf 14161584277)) (node (lf 8255135803) (lf 1044943972181000228) (lf 8255135803) (lf 8255135803))) (node (node (lf 6641530511650192507012) (lf 102265050841116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 76972190040076) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 6936741458422261956616) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 7305757431078695960632) (lf 3285391) (lf 3285391))) (node (node (lf 51129505521685) (lf 136347495530540) (lf 51129505521685) (lf 51129505521685)) (node (lf 138551150198964) (lf 115455096930340) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040911015) (lf 6936777489418304241676) (lf 16040911015) (lf 16040911015)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 6936696433977169445004) (lf 102266661453876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 891817740720455718) (lf 1613893) (lf 1613893)) (node (lf 1958123) (lf 9002893890470824935436) (lf 1958123) (lf 1958123))) (node (node (lf 5033271307) (lf 3277173) (lf 5033271307) (lf 5033271307)) (node (lf 12282290311) (lf 16912449648) (lf 12282290311) (lf 12282290311)) (node (lf 1053955576127045770) (lf 1044957721445335096) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980549813) (lf 945837291782946836) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805715085) (lf 9150395792063801491480) (lf 10805715085) (lf 10805715085)) (node (lf 8929061900174174208146) (lf 909801897895477256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843415) (lf 1098993765584724050) (lf 1843415) (lf 1843415)) (node (lf 17249050869) (lf 6789203553321033809962) (lf 17249050869) (lf 17249050869))) (node (node (lf 31337759301653) (lf 981870488190664732) (lf 31337759301653) (lf 31337759301653)) (node (lf 136901614297269) (lf 860290892853379092) (lf 136901614297269) (lf 136901614297269)) (node (lf 843843) (lf 7453367386077380771848) (lf 843843) (lf 843843)) (node (lf 3178773) (lf 1098979471933538360) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 2483200005) (lf 2483200005)) (node (lf 1319067) (lf 9298086853637220974644) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 882810541734133802) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211051) (lf 801722100888141844) (lf 7584211051) (lf 7584211051))) (node (node (lf 42332338626571) (lf 3408255) (lf 42332338626571) (lf 42332338626571)) (node (lf 90067113590792198824411146) (lf 1117015860944044108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 891820484734795844) (lf 16040714443) (lf 16040714443)) (node (lf 66528440393785) (lf 1098971775351734308) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10403094675) (lf 900803495874592792) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 105012755988492) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278171) (lf 7231754255613330292744) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105567) (lf 8560172049193664806954) (lf 2105567) (lf 2105567))) (node (node (lf 10268876937) (lf 981883680853491756) (lf 10268876937) (lf 10268876937)) (node (lf 138001394393259) (lf 81370236551188) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 7231790286609372577804) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 1044938474623041596) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 4764852231) (lf 4764852231)) (node (lf 2214830105) (lf 12482871354) (lf 2214830105) (lf 2214830105)) (node (lf 57729259970569) (lf 1004406082942500914) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679251) (lf 7453250299084138692628) (lf 7852679251) (lf 7852679251))) (node (node (lf 85771571798154) (lf 7379400270195359711248) (lf 85771571798154) (lf 85771571798154)) (node (lf 1351112876580225036) (lf 105014501302310) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 50033618214931) (lf 1099000917779185732) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114409) (lf 882808885621522468) (lf 16712114409) (lf 16712114409))) (node (node (lf 10182836931263069331460) (lf 98966515908636) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702859460757) (lf 1004410478438940684) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725718605853) (lf 765686706262540296) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 9002857882564526833714) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 917548) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 105015977410596) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 6789149493632830849036) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 1044950569250947154) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852274697) (lf 3342691) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368227) (lf 14362001484) (lf 1368227) (lf 1368227)) (node (lf 1908937) (lf 1098983324385181746) (lf 1908937) (lf 1908937)) (node (lf 66528306159669) (lf 9002839851673342902292) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11745222791) (lf 702645112269930520) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 860278797419986952) (lf 1466419) (lf 1466419)) (node (lf 2007189) (lf 1004418179181199434) (lf 2007189) (lf 2007189)) (node (lf 16980598971) (lf 1044946171204288548) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 119857237147676) (lf 5838675991) (lf 5838675991)) (node (lf 100617327796375) (lf 1044957718492545036) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 8560054936911655288840) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 7305793459875714990136) (lf 3350935) (lf 3350935))) (node (node (lf 51129237020685) (lf 1008926169741606956) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150149788) (lf 14966030372) (lf 138551150149788) (lf 138551150149788)) (node (lf 1908841) (lf 7231952416195958210572) (lf 1908841) (lf 1908841)) (lf 3178813)))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 846763051944411276) (lf 117659824472116) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940559313576148996) (lf 1004418176765280294) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943819) (lf 7748542315054057996300) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3375481) (lf 5033517067) (lf 5033517067)) (node (lf 1368201) (lf 109958679593032) (lf 1368201) (lf 1368201)) (node (lf 42336231399437) (lf 1004410481660166204) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 765703198936973348) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 102264782405656) (lf 1187977) (lf 1187977)) (node (lf 31339638579237) (lf 105012488011784) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101255881) (lf 127558314950748) (lf 15101255881) (lf 15101255881)) (node (lf 1056891) (lf 7305739408983605051434) (lf 1056891) (lf 1056891))) (node (node (lf 31337759285257) (lf 810743593928343596) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622837) (lf 882786897200971796) (lf 16711622837) (lf 16711622837)) (node (lf 942147) (lf 9002902895471056437256) (lf 942147) (lf 942147)) (node (lf 3326229) (lf 7748515319844572790844) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 10000343173) (lf 10000343173)) (node (lf 1826977) (lf 12214435894) (lf 1826977) (lf 1826977)) (node (lf 113812943986823) (lf 909832139498405930) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960527) (lf 891794094777729044) (lf 7449960527) (lf 7449960527))) (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816082649227) (lf 8265123247394833252438) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 1004413780731969604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621024313) (lf 891810587452260388) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14161207443) (lf 9298086838244058185752) (lf 14161207443) (lf 14161207443)) (node (lf 64325524299813) (lf 1004393985764278284) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961242) (lf 630578720796672008) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056415) (lf 7748542331546732412970) (lf 2056415) (lf 2056415))) (node (node (lf 6789122479188201341064) (lf 12214255660) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260044443) (lf 1044957719029415956) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 9002677717688710758412) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 8560199085085080240196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 10134560903) (lf 10134560903)) (node (lf 6509830169) (lf 12483166266) (lf 6509830169) (lf 6509830169)) (node (lf 128106595147973) (lf 891817741525762098) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255332403) (lf 6936777493816350752788) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154255887) (lf 98965710602256) (lf 3154255887) (lf 3154255887)) (node (lf 61026049810471) (lf 122609103093823) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668770955282) (lf 945864779774967878) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141303956185273) (lf 1098981670956531748) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12147925139) (lf 8043591149838238384156) (lf 12147925139) (lf 12147925139)) (node (lf 1098981675319574676) (lf 909832137485139980) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 68725718491165) (lf 882780298319003656) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050849) (lf 891810588928819250) (lf 17249050849) (lf 17249050849))) (node (node (lf 1286173) (lf 981894675969933356) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 122608700391460) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274567) (lf 9002758782482003574796) (lf 7047274567) (lf 7047274567)) (lf 3359023))) (node (node (node (lf 9740205143287027277830) (lf 3342697) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10773348927599370608674) (lf 16643981388) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 50033081294923) (lf 1004406083345154104) (lf 50033081294923) (lf 50033081294923)) (node (lf 13724918087124272316468) (lf 7748479269057321205780) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9346855575561) (lf 10200907800) (lf 9346855575561) (lf 9346855575561)) (node (lf 92484965266054652776169490) (lf 860285394489851912) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 65426781003847) (lf 1044946171204460618) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250171) (lf 127550328897572) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 138548935098396) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 105013292859412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 70925010313249) (lf 6936804508817045258248) (lf 70925010313249) (lf 70925010313249)) (node (lf 3293449) (lf 8560172056890246201400) (lf 3293449) (lf 3293449))) (node (node (lf 85837127537679366701088780) (lf 102266258800686) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 134153237332004) (lf 516143) (lf 516143)) (node (lf 13282196222757368004680) (lf 828739303424589836) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p28004 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21ce459872e8c2b220430a45a390e6168a3ddc8770b451ee643a85a2846b1ee411a47b78f7608d23d9c7b704691dd63d98234801f1dd400747718ee2003a3b6c76d001d1dae3b5800e8ecf1d9c00747638ec6003a1d5c3fb07550eb61fd83ac8a7f15bc29f45038ae2140a282c5710a09141e2b88506896715cc259448988161222246c40b0919137e20684de8b0b15b42c245818ada16022c1c56d0b0542ee13c90baa16b15dc85a50ad880242b280dc5772035428e20090a2a11f184c847506d882641b2839c67320e541862099060a063101c818502f84f640ba82dc3fb20b541962099064a0af103c82b5021881e4082866c045200d4046200901085e3101417844bf8af612fa160c27905810b1613c82c4858709e41614427881e109a2a3c5770a8d126e209849a892b104c24a44938826124a7fac27b1fe90e062018380870b100c1c2438788060e1a1e4c40107910f0e20083c2878310041e0429b84ee0a6a163c279058d0c4613d8310862b09ec18a44e5882a1392225c411089514562bc851486ff100c1bf438388060e0a18cc27b06310c4e13d8312862f09ec18b42c984f20b22224c411089111162088444888f104422344978826125a24cc413093115362bb854c8a9315dc2a4454b8aee152a7f6c4131fd91136208844ca13709e484d422184f6088281cc4032071432e0228ffca1930694863c8690f4b228c3d247b58f6a08d2862c039083d2136437884c8fd7228c3f550c38cfe430620f90bf9012226285ec1291c9942ee17480a9058942e63ce8898a16f17cc2f586e4a16b076480d444d80da17d422640f784f61bdc378831881e703dc0798024883f101c20f50b38dea1c72858c1d901d6094a438c25b10e208043d8c7ff0f6142be13481bea15b1bdc1e145878ada161a855c8691143228c4504f0f85ce0b0a726c4070072054c844841e94c325f453089d89bbb39346ee81f51e1d0f1620083c4a15308dc12081be8faf1ff43eb50a7847e09340df50a58be617bc3a6430384ea0c0a530c3d314c1428e37b83c4a01721f43bfc8630efd1f7e80587dea1430fa484e43c788020f1a84fc4010dee0f1a84ec1cf0439426e31380b1058d42662e185fea12f09cc04a82b691cb09cc04a82ba817b23944c080bd13b9425622b85c3083d424e7f99093142a0e3c51350939fe62432848c4010cca19a41e4508f84e6027c15d480990c620223cec8630f3942362e9871b0d31422e20384a303ee40c482a908990161e7e3fe879ea10f21ac842c88d1116193a841c63d07fe037c1715081915a22bc443507f8c7a193a83ec9e90eba1d3283dc4110af615e422650798d9a1b7c3a6507785e202ac07d8496a0eb027c15c47e591521f92839c14509c90da61fe8368a0e31dec401506f805e1072836c0a7092941ae2bc8189004a072c1295069916a1f7a833c8670f5b22bc3d649e98de61bc42de40db8aa627a206bc0d70026036a832c0a7092d418e0e38540a0c3029c24c505f8b9a417630d862c90db21bc436505b8dde07241d550598aee1004380874ca0af011c21342218ce6051418a421f843e08dc1105055865e04a40aa50538b8a0a0a828cfe7209f01ec455c7bf0ef722ac3bd504d822a034a825c11b01a94126400841ea08f12ac2665045908a22d43d050438eca200220cc407083140f601e903ca08309bc19f82cb050910862038420a07f0344104820f04a540f608a80d48ee720243b9903b8f8a3f9a3b7c76f112e1a0281cc6af031e0e0a81ac0a32069207640e88a9100140de40e88a90f790a0601a8273059a172c14050358032004c0508115011e40ce0d881a904a540c62e38039084140be3388701062d40b60958154a05717241a18284a053103432b812b09bd409e0aa90258f861e6e441879aa0471b14368874ca0430114213501f82ee1a740d386c3203b1ea443788a4a0371bd42a45019814a034280bc4770c0e405636586dd0e99404e20986270162125a3b4c5c10ef61dfc3b48773112a21f433f85950bfd401e2079006a0231bfc1e1500f814a0b9c1624135826e04d41294ff18af6191c25f47cf84f60d3c7f84395830a0e540df47778eee1f3a40ac8631029403639786511166402e45a8884901b22a440e47658eca2032804c80d115221e2415c88d10551f4645487d0a00f11b4213481f901e207a420c76f108140162ef8436a00717fc43dc76910f540062ff85950cf53ff62e88ffc901f1da440747cb8f9622ac3f34fff91561f2a7fec40f08de109a412c77310491f4e3e588ab0fa51fa671e8ec906a23b5a3eac1b902dd1f2645487c88f271fa444e87d48c6721ac4468792831306240c680248c5f18cc2d3862e9ff7062c0c380249ff3060c0c080249fef1bd40e885489feb0d1c09c83149fe73fcc1c8838d12353fce525838b125d3fc609c866906293fbe11c824104393de67bc8f7d093e3e327bcc4a109463de27f6c1cd03a212627f5c23b048608727f4cf97067e3b427f3c26f05013f8e13b85b1061a0a6a7a6cfe11fc63d327f2cdef1b8e0cb47074fe39fc63b7c18f8f569fc33f8419a831d06623b127f1c32306723aea7a6cf4d1fc33f84194833f1d713f8676a83251e9d3d367638f4d065a3dd27efc06500d2094a20dc40708353f767ee8fdf005200b46d74fdf9fba35140198d2c9fbb00ac01880371a5d) (q (ReplayFast.packedGroup 6 0xfba8c4cc2523162bdc01688630f8a1e742ea905720422e1459e91891841463605282c0a3170a9c0cb5189a2de00dc0fb8154a30f054c8128862a30b1acc1d04c0b88aa177c0298438832f065c6058c130326139c27984f5183a30a45c2812b0b92460601b917f82a6453e8128282a26f1ce43a384f30dc9302e0cb81930b9600ec14187c50f3a302c5c2916f02a5305e22885df2131302e0cb85cb00760a0c3e28809036e2bdc89b83a9089e114c60b852b0bd22b5e2e68606875300ec8a742e18bd2112a0cbcc0b0806424c8bf86d7032d067648989110aa224620cbcc0b22fe45c460382af09ee2e140388ad7023e24340cb819d08020fe420289fb142e237c06f81070f1a41a43ba83a905c145fe6058c2922fe2e148c0803b230713d46095181981630a4201909322e2301c32c85c90d6645f28bfc403212645c460386590b921acc01b917da2f20a0a8b8c40108060c4c188911f0cd2048c5c28c29068600dc2e482830f8a1f0c3ce888302a645c40c986b30742424c605517b850a45e633f917791061f0a7fec0411ff945d661486590cfd45ce38d83eea2e3100420183130caa19a433f8c28a2df1004201812302520c4460343fb87f61bac439516d80761dcc20c466d8ce219b28b5c03704f944060749100a24b098407091250b0d45a6132821ca2cf00b42e4833922cb01f44558282a2c70144017807d20e2106a8b0c1770eb2457e12f81a50f4a21a42c3515d83b61c042a4515b81d603b401251598172070c1015157838a1bac1d551558d5a0e1a8a9c1770d3a1412440c7f11101454617b867506bd453e2e5841e86133fec01283090705435686a858486d70e3c0ba869f06d545362a8855d1299452e0c78514a18f097c86348fb8aa223ea8a4c69d0d81451e0e58216827f050c09f8252a28b087484e81cd058d0f960e783e5042d450e20081cf04a5450630382ae8423084409a513f8636447c7a6513d814a44ee30e82c4a2130fa48845139839e428a89bc1b9036e0aba89ac267213944ce12190bb078d440e4399102a263112c25f512f82b605940125127a24e0754188512d80a20a42895c077034d449e1109127062543ce12d90f2a2531ba4386502f862e40bc3398548a24f19c42a451258962448e41a886aa243072c0ae8218a0b70be482d511f82720c4288ec4e509f5443612e910ca0ab1d5482a47a3803605ba0fec7a303f943a6874883290731edc41c47b18f62080a88dc7a50f65446602885e12081445e02180d0a22b21ec4015113807e41240125111909221a2887d0df083d443631d80e10209442e42288650b0d41ae067906a90a7072c0e680249063214c4185109839e427a883c463097d44160e5815d0435440e442864e88ff11fc880c641096119b6336874c85c7190417150ff8bfe43f643d87bea1f700d406550f98dfe0f1a87bc7630f7a0a1287ac7030c5d43ce2ae87550b090eb60e286eb075943c630e82c2a1df1bd486d50ed82c2056401250eb90ea43a64248506a1cf21b42c350e5a116193a871c63b0c9d431e2c390c7034d438614190df8f8e202a319c6330b0d4376377847f0a8122c607484b28a9b1c042a6430f8df6074c18783c88f631ec445850db83a2152a86cc5f50895435e37485409177098c0b1821884571bac45d863d0566221483487ef04560b8a391c1db0e02152a329c7ab10b1193632987230c99435683382028fc721b43f150d3838a080a868c6f50a95433e31d842b096542c63b18800a12b030c16c47a38f5a1e8a845d0770b0d42063ec878e845708ac1d6507f8b0a41de436888ea0eb2104403506fa1021c32831c8490a0941562c2870d112e219a829c8970e1941463eb87baa093017402f8252a0831dc43dc4795846a21da082c1050c9e1e54448503f81c2041a815c55d0b09403e0a28673062d40162e39048a003010c81f4f0f8b82400245fc41320ed22f6016905091771d4c83f48b98aee42c245bc02f212922d613b8f0e915f101c83748ad8072422a454c61320e9228e2b79062913b1024802488d806e40aa437c5c92081218e137905290af00e482a47ff84f2403a17fc27505fd09f6137827c85c70ffc17142bb84e60aea15ec27305790ae613982b8891f102c2474433881210ca21cc40908710dae1fe836a852309c4148428d84e20a32147c271051d0b961ff82e485c30ffc170448b8816122a141c26f050509fe137827e856f09cc15b428584de0a12182c27506090c0613a8300883b101c20e44dd881a137221ac409086910de20484368877102421d44d9881a136226dc40d09b515062b78540896315cc25847b78ffe1eda3fac7ff0fe91eae3ff87aa8f2b1ffc3ca423590de08d23d7c86f0f5d20b6437882c906f21bc41b481b90de215a3fec86f10351ea643787a8801f1ff400747c78ffa1f1a3c5c7fd0f151e063fe87808ee3218c3b8478990c61e22445c88d111520d644688349093228c42448199146206244bc8af1159214e4578852905322bc41447f1915e1fc23ecc8af0fb121ce45a88728eeb22d43ba4851916a2142422c8b5108920be45a882e8fdf22d43f748839106225a42fc88310bd1fe644187f890bb227442e4821913a20823c2c89d0f09168e45485a28ec722a43b1483b915220ea397c8bb0e5d22ce45f872e910322dc3974877917a1cba43ac8b90e5d) (ReplayFast.packedGroup 6 0x443e83091d918be100c51386bd190e0a8c1d081b91622064c5d18457217931be8ec910f23ba31bc8f091e5032600ec14187c50f3a202420f8453164a06dc5dd812902a547962019093074232528f0c7390e8e0a7437251c98076478414151c180a601f2887c7390e8e3334669910f16160a8c64086e5237b1af4513516f85061f1440488b6994300dc0cf9164985b19d461291c1185a472465091bd22de475e8c88c46a2df475c8b78cae994319d46168c2520c2464461d906123ae45bc65051d788020e9450b51c9a0c247948eb91c8a3cb0a7c59251d7a3ba47068308cb5199a4734887c5df080600b422a805305061f143df877f10f601f42ff81930d66424c1d08c809a4f16d434c4c2588020c6c8ec8c2517b631648f2832519a645cc64e4c258636476483084031a4e2fe45f08bcd08a2443c5e982a315e600bc0298c2517fe19641948bd723161c0c20f880b100e1e04441807d0cf646e60c99184984b349c18d91d9179a443c5e98c2516fe0c9c8b78bd6a21f0c6c2008323063a2ffc8b98bd69a4f0c6c8f38c2d064a0c7c69391b9231600ec830910ea37300ec830871b221f32bc6508c7d08a2107c8e082a3160d349e01d906119de349c64c85df08a20a8c59580532372107a616d1d920c231dc8eb8c6f185a00ec8878fe6985b10048c88c2d059645cc62a510f88a2443a8f3c31b23b20cb419c829d18a547965ed832d18b1478e35e829d190147863df887b182d477e01d91daa3bb00ec22891dba21e0a0a8ecc4010806101418983110b62006c14d51758802100c669917518b1475e200840318be45d467751d5a3aa32d422a91cca3ab418422884572391474e05282c8a3a316bc2ec9065095610da8e7c0950191473614f8b0aa3971f1c7f351c9853e2c428e3d10f1fcd471626791c38a4213328ded1c108aa46f445751c1805a1154029840510161e0403d91bf81fa0bd28dec02d0bbe11540298409116e200440588030eca1e043e3887b113a01f403d8fe70bfa17fc12e80e101821d5c31d8104a3771004202862701620b228dcc4031016200c3c087c710f601f443185ff03260c6c1c886b3074232628d9c84d10ed46be016832d10c52c562ea81970806101458a85eb08e60a6c873c011084d2c5658a846d20ae408421380270082139c2798b2515de2ba45798b1b163e2cac1a18863025607dc8134d0f8c26122a527d1bb149d338e3de8282962b11b458a4c63a1ce1fb258ad1b900e2318c0cb906108021d2c1278403080a415c81084270022004c00a802709ce460c14d85af0b6217ac1648499063246bc25f8b1519c6343c5344ce3847a091410c8ce319ba46cc29a89889a1f10ac22a8aad1a1e14d468d51bb871e29fa8dccc63032e4184125874709ce145453b51b396b246cc5d151b79082204a87fc5c521fe218a8dac02d10c5401e455807c98c7065c6319006a30f22ac7f34cd982520cac8c34c63a0c2100420184050022004c00a8027008e01040228423053616bc2d885d90bd60b2418c8cd918c633a461d8ba317c2317c2e282cd02520cac7f387c50f3a05548d9c1f719c5318e20084050592318c5dd8aef16fe2e242e2845500a60b347f387bd0f8a1d943bf843700f612ac07e84cc98c710042018319080a0b246318af315f62bfc1668129065609f43e2879d02aa07dc58f4c638802100c18c84050592460c24c8b150942025c5f98c6308aa346a631c26f00a6102420084030632318c3b28763087204ac09484fd09ca319a8d8c5c91a4d3366200840505922dcc5988b59168a2ba459b91af08aa0cac029849710c612ac3de87651139318e3bc87bd00f603048b58fe7065617146374b159752336461f8b1517ce318c2048273059a0254029832b025246b48b551af96e62cc45ac8b4516be2ba459b8b41081209d4195812900a6027c43191ad8ee21f128c1c741048a139c2a4506188061014610c5f500da0a6a603c037066e067c8c34b858b5e006414d4b3d8c3641820cbcc07170a460c610819709462cf45e2c40502360bd20cbcbc50076172c0cb831b21c210828d5c7c7050546a604b87c50f12032a8d3c4b5202510ce2ef8432a32f1424614c0630895307604f86130919304e04b80ca980f301c6104c0f8caa137a603cbc5006e065c18d8c0f185217241418c0f1852301c5e285c9183a00dc0cb831b0f8a1f0c3ce8883234d303e5e28037032e0c6c2798c130b96303c3e28282981f2f1460e8037032e0c6c3ce815503f2303c38d9196a34f05543408703232d469608a808ea333077c8cc49fd93fa0e3c48451a3823e023a8cbc1df080207e41f98c0e980f19648cb8c06983b04ac0948c1d180e46862008403233f05143398318a33b186c314519b8082109a8ccc70307e5465e20084030caa195c18c814518391e4e13e87c10191000e001800505761e4c1825195952a0e3c5245193880a0bd28c6c401080a46328c8c401080a43c28c7c153217219fa8c4c21507d945d63348312a2e302540654197832e2f123e0c7850f81065e8b88c07032e0cb46148325181e45be2009172984b100c0dc8af78db60e820cbc1970552065c8b88c07080630942e2916f182600ec43187c50f862024441841f08ae2bdc0de83a10d661b6c8ba516fa31230940cb840309ea2e148b7803710c61f143ce81530326149c1d0518b8802))) (q (q (ReplayFast.packedGroup 6 0x1c6c90742c982660b2290ac5cb00763f9a3b9c77308410b2633084de8517065c1388401080a0a2c14487bb0ec6182404882c8a4270b2c8c88b40a4230b2c8c68c36a41f174c8ce405584e2026402a800ea41b100c50a520b978a2cda904c77710152b36146859506050fce34b83f28a8310042018541166e2b345ff86690632005400f904a959b481c8e28acca40f16d42d4862ca40b1d0439c871ca40707e45b6501f833e407a8fec7c9051d478e35e8a60a03f115c726454185ee15042e585c916a645d4669831b069a0d3c8c68c9d173a30dc01b901f059645ac663c7c50f3a05540fc8cc68a8315048c94adb802a007c06a48a58032035240dc0150f9f007c069465385522e4a2a0c7cf0a82046c59845418a82206c3e78653114a2b340cb803b01fa0cdc14187c50efe47fc3ce8adaa03f048c8f14adb866e00ec08991a10802100c58d8b2b025619a40aa920306312b3633a91a109f522960cb803b01fa0cdc14187c50efe47fc5b982ab15d1150640d803b0f9e194c8d0811b159a2d945988b490a8222945bc454186861502452c401080619a41a4831290371f3c32991a105ee2b6c5a98cc1173a00dc8fe9193240e48142a0c2830cae04ac206819704e20fe43de87c50f8620ec3ce888309ba137c81681530cfe1a0434e81770dd2155c0e382570ea21b0c80f88a500a2206c11a876301361502902c0fd006e2d4c9028196a40f03f417b91fd006e065c8ba8cd306923204902c2830f8a1dfc8ff8113161547fe028819f00f147f618d8d03868645d23e7d1a10802100c8e2911f0caa16d418d834b0f9e2d4c6608c9d1a06103461b82cb04fe1ef48fe819704e2100420189bf138a0ad614582b50b4547f620289a48f9f100c200911f063600ec3e791d3a356226a3e7c4030802447c1a5831b238a19543e78bc516f22d3c340870b16d941362d48d158b6a18c2681c401080a474a329c401080647ec01d86530f9e471488f865506360d1c43187c311062f145bc8b4916b31af433f4653a3f6194c598803b080e065c2f0840323fa2bbc0288457116e200440588030f921e043e3887b052201f44319099071a064c18d86b307422e4a451c03d0076218c3e287c31012220c20f867f089e114435e8ba31726045403181bd011d194e8fd803b080e065c2f091a104e2100420191ff10c61ef43e287c30f3a20244418d03206222dc20f844f08a22d643298b1b19ba00f408a8063011e064c0de81531916048c35e83190caa19fa329c83b0256195c81681530b46137426f867f0d02095c0bb84810dd2155445186bd0ca6069a5acc83b032e09c45b28ae916b204ac32b80630b46137426f84fd0902111c25a8b5e9a0700ec43187c510121e7420391a10802100c6818b6516f204ac33488b7083e054c18c8ae9089e064c00a801b2345340e01d88630f8a20243ce8d03231a101c8d0840108063104626812b0cd2055445b831903be2bec00a801f2099340e01d88630f8a1e746818d1502460554901c1df2401340e3e2879d032e17842008403025605540ef8d030632480600a801f0236034a681c6550cd2340a8ffd1a10802100c18d83130cd213ea681c407032e09c43de883b0b46137c3098533167a340a8fec40502260bd28fdcbc516a547e629a848ca3ef1f1c13f51f581fa464a8f9c07b201617f28f8cb53059a30da8f7d1ef005e00a45a951ef961600d457451ed8bbe17f2425c28321be10720cbc1970542212a8f5c03b005e2bca8f4ca3d071e29ca8f3c5b50591479636b8606a3c704ac68ac4010806468418c86691a2946ee094812b179a46845f64cbb812a025c61b91bb1975475619c8282a39b00bc20f907100f5418640a87b8a0a31d94400841e99d3184c828908e996b059c0df4c6f805e202c401878110f601f41c79098984b0e3c4df4b8585862e141604b158efe4702425cb1510962c4658885c50b862f6a588cccd0b962fe2425cb15032e3094637884b16223332616c7eb0f652c4601d906119d20a0c3e28809053e2c94229841e9097065c58a8c6f184a30b465a840700760a0c3e28809116e2c4241ac83510952c466128c6f080610148f1803b05061f1440490611622114420f4cb5832e2c5465a91cd050532d63df887b032e418458a8cb50bbe100c20291d50bfe115458591e380c20a6c8f0c5a50b5e18b28eec361238a0d6a8ead1e3032d30b60cb8b1520c247540cb8b1518de30b461291df162a334c8ecc6970c5d47460998762a39b00b48e651c58802100c8b7c1390631443e08a90bd807e06dc23c808ea03b05dc8a4901d034931be6168bdb18de2fe2677c61b20c931be8308be108a2100c2028c6f15e60184151829b17a616942d78cef10f221f43b28809083e10640008035166e47445f3849d17e533be60b86bd17fe1a5c3144c6f8bbe014c2288407116e20043b284370956202c3c0802f00f603f48e24c2d985a30945ed8c6f19de1acc8308be117f2114450c852d053e2f845ed8bf908a2177c579802f00a6305c43c887d0eca1dfc21b807b095603f42674cef880633bc84983a117a533be612906117c22f6c5fc845123b22f340c990bd09ee2dfa637d06117c22fe422891d9179a100c5ff91e1144e1af45e983a1032606e485e8b7e985b309483087390e8e30b46378ce9196a33bc203803b221e1b94151916f1621) (ReplayFast.packedGroup 6 0x197c375830491e701b486c48e587ce428a3f9c8f311f623d208ec58b023a1342218d1150bf9103e2b385630e12431a0f5c3a3058d039607284250c5903960728041008e009c00a86090c3607ac099812b1a9235146a8840f0f7a20343eb8d52881f17242da840f06361fca0f5c0e50c3616d432b84230082011c0138015002207ac6a28d5104de172404b84310f7a103c18d817d0fe70cfc18b8d4d075e351c1668fe6886316bc304840d1076168c3b184dd09fa10c46a7440f850a0b3430e8d4683d703943f9840f0b920d0c02081eb0c36182432b8423004e1034421889b0f76137433f86b311ca177c21882830b5e1ef43b1809715ae3692472c423002216bc27e844b0686186c02080271b3648d46ce47f3804e103c2e483432355103e020861b0c12195c6b1840f107e20846b287d7812e12848fc440f8082137c29a8d6483d709bc139861d1aad05f60be832d065e35120becd4906863562072c041245e369c6b4826f008e35540958b29165a10940138017002a004c207840d09aa186c24c85330fae1f4441d84df0592136c2cd85910caa35f489a85bd1b2a486c9098d79012a239415c8763074603946b5817d062e36b418d91730f8a1e740aa81eb03c208d43f992308faf004c020922f1b4e186c24c85331ad209bc0238d550256108c2128027002a103426a87bd245a0c6c195833d066e35f46ca8d872426486c8b98fe71af236b42c78591012a137c42187d7001e23946b583a306220e6c303522d8f2e48b40aa522f8082011c6aa8027245e36ac91ac097025607dc250853502aa1e5c406883b091a48ce2cd84dea463197433083aaa45f010491784a11b5548be00980411ad2011c6aa832b1afa0cf46ca9213012e009c9188fe70b1e48bc3c1880d091a14d46d5522f804e01040238d551ad2004c1958d7d067a36549098097245d48c604b87c50f1248be065922d83ee36aa6b5c5eb0bd235ac02d8d9ea0771e2481d5213859a35e430e9212a26b0b4489a522b8b6a0b1a6a7c44b1a9d48a626e8009087146de8db84d8a44f0cfc1688284a43718748ae82c6a4270ebc1635211868207d4816520d8dea151a901c61d0c61466630e862ca31b0b9c89d51738b8a3f9a89ac33d03ea409c1424cc78c36125a659c6270931024e206813101261d8a653c5e100a20a3a63ec5df08aa014c21b4c558bc244b2629c5df08aa17fa620c4c508911d9e7ff87669753210c3cf8152972f02bc05883c6971f1abc8a54acd8b4e169425a84490032125a4e0c03b0509228e1f491348f9700cc0168d368ca704cc1928305159a0a121f9d07508410fc656682828517482c2a08cc70076172c1f883f305162d145988b4f24260cac09482850f8a1e7490181548517194c145832506562e5a145c6530b9600ec1458b97050604a43de87c510761e744048155084213a465389c119550a2e32985cb0076065c20182830f7a1f1441d879d10121084145920d06ca1f2c094815502a6064c57b8c408f9700ec2e582830f7a1f443e5428b8076172c14187c50f3a1ef43e887c70ca60a2c3e5d18d17120b2c1d2908f17521d0412284e90a922cf2145c6970fca101c202812902aa07e42748d090cc20c1418183a507ae310c1458a0e8ca7172c01d8b8f18aa0cf414187c50f3a228c91343f386be48443e583f318aa2e3c32988a383f231aa329c23d048a086c4ab43f38b9600ec1f98bc1196604a414187c50f3a05540fc8d2087e7065c20084030cb20fcc5cb918d1712228c1d28bbb14260d9432943f38cb2172c01d8197080604a41f982830f7a1f143e187e50f3a220c18181530cfe0d940c986b3074231f21f9c1290cb2172c01d83f305051f2e90885cb00762d145988b4f24262de409482850cb20fce3de87c50f861f943ce8883060a215c1eb868087e3331c905854107e20fcc1ae9211244a1f0c44187c50f3a172c01d84010806486c1f683ef03be1c0c0aa81570252064c63b8c5321261acc34143f38b9600ec200919907e60c6c8b943f38b9600ec91287c5101210841f98bb5093a485c5d443f3807648943e2879d231a10043e5922703be0fcc1f6522782aa04ac2748c66a44b172c911c03b05051f2e09485cb0076065c3de87c50fca20ec3ce880902aa108462083650f960c0a620c4e91916323c4e0c55505911f2e3308129032e1f2c17f8741048a100c27485491a1231042aa82b3138146660cb8b4516622d24094832b06ca0a0c3de87e5060619842748b6487e3482c66385cb007615045e28b45166204a4195919916f2453c1f851998cb20cac0949198a43748442e5803b171e2f0432c82830f86220c87a8680a423486c5c7834318ed0fc61a98401080605540a981df03260fc2663d20b0a82065c62c8b53173a48441b28c812446331a1f8c3f10d160e82911c12906564884669865923314886200835322e5331e62c8b9d06563274663918d186e0b2c8b54cc7993a31645ce8129065600dc6635211865600dc9108c9d2446484413e52238252331a910c037065604a490f8cd30e3618ba90fc5c90cb20a0c1818acd8fca1ef23e5cacd0f7a0a0c2c8858d06061f2c1464acd8f921f945665199806e17248cc8282a43b046c06b519988021f143e1879d110605548cc86809147172c01d90e10b96101c45b88a315dd486e196832b178148664038420a42f)) (q (ReplayFast.packedGroup 6 0x14a44628991029e260c3cb842b0ec633b4025844688c3018c23084468f0f1e1c68f4903893e108247bc47123351e1e6958d511a02025c25089071206243c5df81f701961e1c3c4879b0f8a053c00688f6921f241c4818d2b012213d466885c711f2202c3e38bfd050a0ce4485c1b9192d241e018803512162efa481cd2b012215e42bb890309ea33442e388f9100e220c4838d13082a41cc639816702c619645fe82d1065a32c4340870307ed241e6958cd10b8e23e44058781100220ec4068d511a02128404b8091124e195c29a848909be0b240918c7302ce06e40db8529164e2414676842b2381241612685790e8a15ec2268445070a16c418a4903977e07dc5fe85c90686453c0ab48f7911a2ff2478c42121be2702460c5790aee15ec24a8493003e16d427247f38aee2cf235bc5770af602c4313849a833b19a418b413b83ee347a073c50109fe12bc256879481c7038c0738762812315d42bb8d1f027602444a289470a9e24ea048cd1f1182024468f85750aee04ec3f986b7047e091c0ce8cb104360f6c1aa8918833b04ec04885d317fa06745bb82cd2406312a0cecd1f0aea15dc09d87f30d6e02441a98bfd0ba6067410a8bbf065631cc475c6690db61a62048cd1f0aea15dc09d87f31a5623ac5df88f1033a23dc10a8b7717fa0cb46398091059a312c461c3af07dd024668f8091118315d44608551120923062bb8902812323ac5df8d1f0aea15dc09d87f311ee08545bb88f1033a34ac0ef89270af6251446088c3127e251c2a7815d17fa0cb40198c7311d2344c26b85351a02241c18b85b10b6a126c0488019016241ec6258ced059a45c42178d48920f347c09d88f1033a34ac5fe832d18e623ac5df85750aee1fcc47b821516ee0ebc48382cd189523de68f813b11e206746958cb1067e2ff2478c8eb177e347c2ba8577027605ac3f948eb9a56347c2ba857702761fcc0ef86b7047e091c0a3821b11d60c6c1a28c7317fa04a401b85c9029b453c0a648eb9a3e04ec695819d06862ff20cec5750aee067209dcbfd11ee1c6c09d8bbf11e234ac1a1890c91d315e42bb88fa8dd715e42bb857b088a111c2d78019093504ee47b871b11e21bac5fe8d1f0aee34ac4748b7700862cf40b78d01027604e46898c730a6a0cb448848e991e223dc3758bfd1a3e15d447488eb0aa6244c487890491d715dc488890f120523a647588e9121f0cb41668c7318960ebc1f6477380761dca375cbfd0dd631cc47b88f1121a0cb438d8d2a8dd723dc10a8b7707d223c438186b71a3e447c09c836306da0c5c61386550cd234ac5fe85c900661bac359867b1132202447c890b89ea334247cc4a308411bae01986b70aea15e429884f5089e334437582a7164d23de47b873f0e6e13dc38e48f791e21cfc39b871d123232c45df833d17f923c635b873f0e6e23c434b871c91e30c6c38183450e360d446398d2b177e2ff409486590b9200dc0a988eda1721a0235bcd1f0e7e1cdc3a2857720ee1b94498871d12160fac48786b71286154c47c46b79a3e325c39b907712621cfc485871d07d6243c1f38d2b15ca15dc3ac86b7125215ac2bd855311e223b4377900d11ed243e2ba892a921741dc39f873712621c743a286e51a56325c68f8ae50aea369c48b86b712261d642b585770af62444487855311d60fa448589150dde403631d900c9263347c2ba89310aee24a283bcd1f0aea15dc83b891921221a5c3f9c7f321b225042ae8944a1b3154c2ab8946a12341dc48c8d1f047e091c848816b043542462bb83eb125215d4498c92b0aa224c248ccd1f0aea08fc1238577122624442a88553123223ac27b871b043541de64b8bfd066e416e27b8bbe8117022c26542e381d20b8a6d3c33917f936962358d469b3b00ec5fe4d9b9aa23402493c9270aea15ec29484c89af31e143be4d53a0ee19426a4c7850ed52206377888120b5249e2bc892696bb03f42684b51888e111400885a5084d2ca640587811b364702576c13b09c9199e5bb8d490b86199c5a88aed166a00e420f880b0f3e2ca45b881f902aa0cf459d4b298af215dc091812b02522da45a3867309c92bb65bb866716a235242e184f709d62dc45be8b690e16195c6a9841f100e220c340833f167523ee20a90728ccf23ec6a98d490b861074400880b100620ec3e3887b16521acc5768b5d166a199c5be8b3b1ad70d0c1414667847e091c2bb857b0e3642342da86670cd22dc410c8b69168e0b2429a8b63093602c484883f496bb0c6c1418b3a95db35246a985c3083a200c43d8b2909ee2df457686bd06a22d32576cd491aa6170c20e880310f62ca42bc86b310161e046b584f716fa1aec3e388010f9215ec59d828306722d346bc82a715da366c5ae844d167e31541b183a09b37200c43d880b0f0220043b285df18fa014c2fe910d00f535e62ba85791a92170c20e880310f62ca4359880b0f0235ac2988d7908f22bb26bcc5790af647048b18d639ac62d726b5c5790af6064c0db8aed238201f45ae80511ac7113459f4d5380762cea47dcd5111f62dc26a8c5770af6353e30d84929a9315e42bd844f08ae11445768b5d1a8f018c2234b298b8615e42bd8c1716ba113459f85e10bfe113c22b844700c62bb247dc49d09462d8a47ac70103b60f1a375c05100fa1de43c087c910160a442c6841e8cbf) (ReplayFast.packedGroup 6 0x30e45ef82cd19d124662758cc5012e15e42bd844d088a111c60a85b10096018c1388b0f0052245c62e839b1fe9245e20582c902661db2482c44f0aea15e42bb857b157a2b04298842b02ce056c0dc8cb9144e3214482832318b914ee29d85390f2924562bc857b1856113467949078af215dc576485982720c5a3d3c7a709d634323d3ccfd01220184692885909ea332c24f85c10842200c43d88550f4e1acc29389071646244e22b85fe920f15d42bd811f09a11e9e0488cfd00c2349442c84f51996127c2e08421100621ec2ba857912261af464981b90a6211e42ba8579012233f40308d2510b213d4665849f0b821084401887b12261af464981b90a621aec483846300c2024469285c110aa33f4665849f0842200c43d85fd1646202c3c088010eca339c0298c7d087212b428091cd00fa04040d290850f4d244e0308ccb120e21542e085fe921f11e429849078aea15e422784570a6206dc59148c5964611846734859806a13d466548558af215ec2f085df0fe7308c2268ce68cb71c6c65646158e36480a2d0c4b1106e1852048c0b500c208fc12384f717722eb410c84a1012e168432d87f309da2e842e1803511f22004405878b019607ec0488b9a8fe72ee405a823f048e08645d885350aea15dc4a689f703f645345cd871b13f1196e04b84a106361fcc41d8b830b8a00cc32d87c50f122024065842103f62e845cd84ed069a2ec41648b908fe70c6c3de8b830cb7171401982848b4313dc2d08b9b05a22e0a2d0c5d30e362e0c166920317190b2629a82c881231c6c41d880d07ea02445d885350fae0b243098b91075e2e32048c71b0ba61cfc2bc82470aee10548399203079101d63348139069e0c5a030c09100c22ddc03a8bfd05a20b346588c4b0a7f187409dc5d30e3618aa048c07520b604ec29f809100c208fc12385770432253229fc4f700e904ee030813b16ed09362e589c0812301d4274853f1a25018603a85770af613a46898d1f0122018429a8906812301d427b8bbf012215d42bc81930b42113c29886db192e067c593803d2349018603a84f7177e02442ba85790326168422785310db6325c0cf8b270d22231412687450aee15ec031806119da0e142158a51071628d22d0c0751a3e13a468987f31a0214d43f98d0110aa334403a84f7177e00e468f88590836200441d880d012223140bb84e91a2604ac2038ae50aea15ac2bb84df0b36168432d890f01c6123404e891319da141c231884f154e097c3db491380ea13a4689885519a213dc5df80391a3e216420d8801107604ac26f85a1080e202c462890f085e003c04f8c4b1223174c8cc490f9a3e21642bb857b155923162bb857b118a241e8368d00918b01d468f885909d2344c2bc85770a6a2aba42cc85519a212746cd485589e601d23facd7900f51bae02d85e3086d0eb632b88ed205901d61d68cd100ea3544680849d1a3d0eb603a83ad09962dda1d6cd511a02128468f4075875a334403a84cb8aea15ec236811b099501d61d68cd100ea11846768b770af208fc12385770af611d427384f51a3e344c5df821903ee1bac68085351322264c21589828dd711d42bb857b0926169c8cd4075875a334403a8d011a3e2ddc11f824709ea2efc10c81f70af215ec2368985130e1bac4c0842b19d901d65bb8b2700520eb46688d2b012208fc12385770816025c68f846d09ce13d46898bbf0432195c29a812b03ee23144c184df00ea1db6420876c875b36741d6465f84be1d642c2840fa1561b0a1d6c3ad081e14fe68f85351b350eb62078d2b0b8e1084403888310021f94405809115ca15e42b585771a2610548398c7300aa13ac5df40558cb21e7c2e38407065e215c09486810cfe095c0e3865f060a0c0c2ab853f07ae05d442a88590fd61fd43db836b00aa0eb2207cd2b0b8e1084403888310161e7c40087e5080e024457285790aee103c689841520e631cc13a86591a3e13ac5df832f10ae04a433f825703ca0c0c3d9855d0d011ece2ba85790ad615dc2bd8abf157605fc8a980e30cf321243d9440f9a3e024469585c70842201c32b88011076136426f812b177e048c0bb885f10161f1c0c9867900e200fc483831b1b4e05bc0ef840e8cf3171c210880b0f8e19e4483c28317f919e659385c70842200441d865709be04ac5df81310246002c04884d902ee201c42f880b0f162b942ba856b0aee15ec6d389070e121c2c33c8cb1121e149c5638abd04be15740d289990f4208543ba8b7701c2031a487c31b177e02440c985750af215dc2bd915f0ac62a9c0ef845302de33b40088446920f217c44185c70ac2458433d48bb8d6614c23c3c06320f511862bc857b08c102463c3809109e63342048c7871aa2340427b8bbf1a3e00e424e80910842172c5fe40918f0e13a46898d511a02347c29a84f7177e00e409580910a562004405883b0f3e137c0a9814f0caa0c6c0fc908d19611e1e3c38d1e8edf1dbc40347878f0e2ddc04888bb19a2175429490209177354468080910aea15dc20b849d1176059c0b18907121728cc4ad85531461241e6958da7121522ee6688d2b0af215dc5df84fb007240c420a9073101631cc3cf8129065e054a3c3c787117613a468948bb89e613dc68f8d511a0214d404880b5048e22ec6688035012e102c49385790aee15ec5df81f70256)))) (q (q (q (ReplayFast.packedGroup 6 0x15ac2bb8bb1082a41cc5c8812f0a721a7484c45398a0a213c42487b710ea07cc2bf85628a0716842e0803511f2201c44188010eca102c56785790ad615dc29a8539176210548398b9104ea19642a886b50d76168c305848310ee213431985030a0a114402c84368c6715d42bc857b1572154c4c745a18af215ec2f085df170e11345d345518cb219fc1968b82891726342a98ab6834712842bc85770af6139c5d8853508da068c5d38aaf155a10ac54d41a38af215ec5a8400d89ea1e9c048806109d6003420385c3006a128c0d1848b19ee341c32b8421100214ec2d1826f17d514ee2bc857b0bc2177c60d844d19b5122e251803500c2170c20384eb0af215ac2bd80970c7e2b8468c85a108ae22dc2a888011016200c3b287c9101a1e043c5887b091a122c37685390c6633842268c1f0bc2014462a828f22c617fc2fe869f0c7a05d435d853a8c67177c02984ad0c6518fe25180350fae207421045a180c2170c27585750af22c740db870508423384401887b08f214c43598c1683471e9c048800d094600d403085c3080e13ac2c981a319ee346404b860b0c1e1084400880b100e1e2c441885f0b422c743828ce108a218fc02d8709183d18fe275870519c21d9467b80971a3216742cd8763113a048c241872e8b43128c01a85c30842200c43d880b0f0220043b284eb15c215d42b5857b08ae168407e84d108c633840298633887217fc03e86b50d7646cc8a945a18946154401a85c30842202c3c586ed08ae200c43d8ae10ad6031c0f48895239a1ad435d804f0f29154622b85c3009a1ee20d1c59b0f4e024400684a3006a01842e1856b08422004405876510761e2c3198adf1a0e068c58c84570aa2137c0058009025a04c42d0863f0dda1e843dcc0ff23991e8641c84b08ddb128c01a81f30202031a2d0c5770af631f43dc8aa08aa3115c56f84a3006a170c210880310f620043e487650b2615e42b5857b0dda14dc2a88c7d19b6113460d805118aa0a3c8b185ff239a17f434f863d02ea1aec07f81010f291546376845715be128c01a85c30842200441d876510161674203856b0aa21fd426b85a10f411fd62ba85790fea2a943dcc46319b51e862bc857b09ae1ee40078cdb00a2113460d45518c7e1bb425180350b86108440388830b36154433d86b50d7621cc43b8865104a08942c341a3812218cc68387a7001a128c01a80610b861084400883b0eca16742cd840703461bb43828cdb08a21e843fa84d70f72168607180950c7e1682412c83709611eae3d588b28feb166c2c992288f73135c21787628f431c1466d86eb18361c2623c81b70e6e15d42bc87450a620a8c37247058af215ec6d241a3836e01c425180350b861084403885f1106202c3c58801107615d42bb857b09b2137c005812302f61c2455d893d04be068c23c87a10f4a2a84422886908a2161c39085068c671e9c048800d094600d403085c30842200441d87c90b36164c05a87370aea15e411f82470e8a025c30985350592136426f8009024618cc6288c7b18061c14597803f036e11e429886e5068e0a8c0b78c2b043a0a441d7836306211c16401887b10161f1c3c084a3006a170c22b889510c617f43fa807d0eae0e4480e46338b3602443d3800d094600d403085c30842200441d853509be13640918009101a025c24482c90c26200c43d880710be220c405878b0c12164c382872f0f7219ec33f870b0672209444a8b0116122bf431983af00260b1a44ac5c31225209603087370e8a15dc0dc85290dca2c1422b8aa88f73170c210880b0f021af43dc819303722c1422b807c8f731af42ba85771566458449c472f812e1c262ba857900e200fc0db872f0c6719ec33f8709063605bc0ef80c70ac603841308633020d1c162cd80910f4e0034251803500c2170c2108801107614d426f813109b205ec091880d012e1224403885f1106202c3c5856b0e0a00fc0db87b90cf619fc384831b02de077c063856301c209842c3886515a21dd23dcc1b70aea15e4397c6b3121d1c1604887a7001a128c01a80610b861084401887b0aea15e43828af508ae1ee435986bd0e5e14c23dcc5930bfd1c1604887a7001a128c01a80610b861084400883b100621ec2c9844f0e0a17fa397c1b917a91c1603086bb0d6a166c568889515e9003627580610aea15e465f8cd7198a170432b87050d661af464281b90a6211e4482800d0e5e2f7a006c53508161f5c411882510821ee400684de920b15e42bd85e10bbe230e60a844d19711cbe2b58ad90c16018435a86bb0c1e1cbc44585930066113c32b85c1161e225441e887b0c9e17f244ac60b0ad6183c43b884d10da113c29a84a1012e15d42bb857b09b2137c004817b0262141c3fa858701ce2aea3fac1f302021fd4063470599ae13ac662865700c2170456c856b120a246462e8bdf04de1c142c986131872230c8018894918719ec33f87030e160c6c4618c9e8e0b14d432b85c108161f5c4118825110621043dc867b09b2137c2ed85dd0bbe1c14384817b21d5246632b82c91076224c33f832d17bd241666b84eb198a14d432b80610b82025c39b8745089e24143728919197211542ef8b0f05463054138805b124e317448b803317bd249e1518c1504e200fc0dc80b5047e091c09c834702de0874493839b0621249e20583a3075e) (ReplayFast.packedGroup 6 0x1c14670860b0b421ea4095858d0b2a13cc482886f0f7a1f1441d879d1012137c0aa84210aaa2152437c7a90b1a1eee14181a28117132c47485df0e0a338430585a10f5204ac2f082510b1a15d42bd819302a61e6c3ce880711321eec48a84f3120a107c227808a8f7716342ca8b588c1706dc27744cb8996168430587a9806e068a305c60b03451dde0cf85df0bc216342ca901f02a624143ce84f311322d6448a460b899616842f085df04a216342ec85790af60a0c3e2877f0eee11343828af9033e182a3bbc5e10bbe094426585a118c204a43bb8c070b3d1dde2f085df0ccf0a7c60c44cb8bc2177c2c685f7028e00340d181b509de064c0db859f005a0a0c3e2877f0a52199c22b84cb1209199e2ba857b16ba0202305c5790af6111483d844f009601f22cfc5790af62c4c2268af889df13dc2fb81a30bc2177c128858d0b2a1cdc2ba85790e8a245437286bd0a6213d422789050076430a257c7f5001a06d419c8251074e0a7460c43a7808615e42bd844d20f6304400c821501b109462bc857b1912113460640038aee2cf43fa800302621cbc1d3861d014a0b141798250874f018448a83a700c224542e08bc7183630646048c0504de102c32c86130f761f1c8d7870515f10e9e2e085790af611345f28cdb18c230f4137840b0cb2184c3dd87c7235e0a8c589400382621cbc3fa800d00c215dc2ec85990b2e16342f085df034624540da8b3d0a76000c60c8c0920f6012c00c806315f200b48d787bd0f8a1dfc404807b01fa0944602809f0ec604cc60f84ef083e2412128c0430e7e091c30e82c7203208541e2400380c215e42bd844d112a177c630832d0aee2cf429d85950b261cfc12383c9187a027c1288ca3074a0b2c15d80030fa21ef4437425186a246220dac5790af6358a098c00d00c215e42bd81b50bc2177c6b18061036a178439785df122a17742ed85950b2e17642c987770fea0d1c09c857700862cf429d82510faa1714137834711d21cfc123856b078e447c1b68ad5183e30646028c1120f6027c165833f0096018c57c827f005a1ef43e287c30ee21f443bf8883025a04c484782b900fa01ec1d380df04ba1edc45986bb0cfd094602180610bc2177c48a85d90b8a18742cf80a518320b1c83d83af0096018c6088af9067e00b414187c50efe01ec07e80d4836b01843bb87f5068e04e4397800d0e7e1cdc1288b7d0086182c61581b502de085438e862e836b15dc59e8d0711d2346420685c504de064c0da8b2f005a014403e87790f920a3c62a82db06c63fd489e8655095e3142305c577167a341c4748d19081a010c03085c504de0d1c09c873f048e0a1c1b6859f122a3fd488f8c51078e195430982150546168c0b78b2f0ef2064c01691c084a30a74128459f86da3fd42da87fe84a31fd40dc8250851b1f243bc42518fea0d1c12887f50b3e1cbc146860a8b3f1fd4006859e8c1704e439f8737048e010c0b78215078e1c748268316851b1fd409c823f048e187489e82c3058a0ebc009860a84a31ddc3fa8347027223a4397800d0e921cfc12887370aee0bc415886b7051a2cfc60f8c1b008605bc10a8c230e3a304429a833f0e1628ea146c2db0eee1fd4397800d00c20a342cfc66709ea2d5a146c347027223a41c4873f0e6e010c0b782150e3a1ea42cf86550cae3fd41b184f5051a33143e4803b20091ea62e287a91226102c48c8cad195214d427a8c9f007640143e4883b051e002426f4919867e1c2c27a91df1995244e67e870b19491ea63d48ca509ea0cfc65f890f8d0200ec86047a984de15d42bc8577121e0cfc6568ca90a6a27e45618ac9128a1ea416b490f881615dc2bd8681147628dc44984830b451dde3fa88e907121cbc00680610e7e1cdc2ba85790aee2cec6018bf1167a2fac0d187770562187405282c7075e2f640dc8bf70e3a14d438589f915862b244a282d50f5305dc12f81a50f521f720d1c5790af6068a3bbc577167a2fac5e5861304e617044748bf10cae1034021834702721eec3bb890f0fab08543ea490f868e04e439f8247078e447c18b836306da16c45e382910096016c83d8be4917b029416248958c3a1ffa412c7a7104921de2bc857b1a8d21d63c08816907301448b248258cce2d5a397c7f5001a1e9c39747f5801a2cd43d3c5750af61e9a3dcc5d52041126e2bb857b014e126a3d5c0a520951e9e08d84ce8f430c541e4472f8cce13e45ab400d9aa20032384d11521311bb661e844d180918fe32b867e8c67007c0b7460f80a222f2305c21d02dd167617a829d05e115fe09c816e8aa3115c457453988ae31ba281c61d058d12be30985a2834717842ef817b978e11345f2412f8aea15e423c81bd0a6102462bc857b21ce111a006c0b500c215e411f82470ad615ec048800d17722eb456782191786102c04b84a10b82068c5d0803511f2200440588030f9220343c0878b10f61684281848d0b3a182c307812f174e11343828b8715e2014422b86ed0ec6426403e829102f21ad435e86bb0f560692097cbc317722e842e0803511f2200440684a1012e02d411f82470432140c246860f0c16167424485a10eca102c2bc857708a212bc0bd812f08722a8c029847915e104be22885c1006a23e4400842f025e1d8a0bdc4d509f504be0bd85a10b8200d447c880310f6201c42f8acf0af2)) (q (ReplayFast.packedGroup 6 0x20ec05a8055009e15dc2ff85fd0d661d5c59e85d303ca07bc07386690d321c0c0988337067a2ca463f82a3161104c65f58bf7026214d424e856683df174c846871b1a2907962bb8b3d025605541418beb17ee04c429a8c0f211905ee00184510b8615dc18d860b007204ac20f8801101620ec3cf87c702aa0a0c59e8beb17ee04c4164834d179d052614e805482632fdc0fc8bd881cf039c5e7833d18ad039e195832717b1027617382c080ab17dc02a87f5001a2cfc5e384eb183e171413780030812013c0bd8c2b0cae027427a8c1508a2052420f88011076168c61186090936306c09882c9181102760bd8c2b0bee01543fa800d167e2f1c04e85c501ce000a0bdc5f700aa1cba073cc0d0d7a472427a8c14813b010c18d84f718560cb419f83391812304460681390fa9015661180030346305422881490b86107c400883b101a015460f817b15aa02746a88c1a813b15d42b585770af614d424e84db1566137c5568a9b0b3619742948527091a24e455a809d04be1d6407341b58a6a48cc3eb41a388da15d42bd84c880ab01542738c1480ab068c22780030812170c0a4841f100e220c405879f10021f942bc8577082a41cc604827509aa05ec56a856b09d2308c615832f0cb201520d1c00309ce30542e1814908a2139c60a85790aee10548398c0902f615d42748c2b065e196472690c3032622ea0bdc5790aee04ac0948c1f11f630220a4c03b178d024640a87c48007000c048409986820eb202ac85721863934340830303ca07bc02a855d0f6502462bc857b02f5000e2fb81a30fea000c2758744800717dc0d1800d036a1fd429b859f005a1714137804f081a104448a86570006306404885a30f7a0a0c19f80990b6212ba048c6090936052466d40038822245432b840d034617dc3fa800d036a010c2e2826f0a6e167c027873f0e6e15e42bb857b089a2cf460d80030b4618243098c05014a0b1c04887c5101222dc1d385d50c6203641f4871c812314dc2cf802d0b8a0a0c8d7833f04b20ebc27740038bee00340da85370b3e00b42e287bd10020a0c45b8339074e09442ea8003089e0242208c1a30c150e9e2bc857b1185068e1d385370b3e165460381a3053a09421d3c12b02520e9c3a2867304b1068e60c84110a6e167c01685c505061efc43d87c311061f1440485750af2301c8bf82510326165c22785310d661b6c48a81a30cfd165e02785750af2107c2ff8c150d661174298459586360d0c19e83370656245412882590cd21b6c84684ef8af215ec277453b8b8a0cdc6038009194114de3828666899700dc89a43a78af215dc091812b09ca1d120f5c215222d068e2bc85770cae19643a2907304b1052630987ff1879037601b8d6a81330cb419c825904a20db47fa408b8fca09d42d183050c1207aa027c5f70bb217842ef804f0b3e1e1c04587f5013209442fc84f7122902663c38768811717842ef804f0b3e022c60c81a3066e0a8c128404f81160c6c2ef85e10bb217dc3cc8099122a013c00687f5036a068c0dc8043065a0cfc12c813902de08541d38ca2809f177c2f08099122a176c4828457005e022c3d485dd0b1a16542b5832f083e2004405883b0f3e1e0412c88e90e8a037409584dd029e137c0e3804e81bb17842ef8099122a022c197825911d21d142ed890508ae00bc2c6841f100220ec2ca814909be066c2ef85e10bb6241404c89150116052406e87a9032a15ac2ee859508ae00bc2c6841f100220ec197825911d21d1426e8507109e1edc29b885484b315e42bd84ca81bb115c017858d083e20042cb8599009a1d8c06e91cc8133177c2f085db120a115c01787a90bba16342ca85970b3215e42b5857b09ee1684274841f10aa1d14400812b1076137426f85350a6e14ec35b825903360654283884f0f6e01343b180990dd909662f085df09d21d1442a859509ee168409585db120a115c017858d083e200441d84df0a6e137440587810f3e1ea42ee856b029e013e040807d04b2013c02686790a0d1e662ef85e10bee09442fc89150e5e177c2f0825101160cdc0d145f981160ce40d145db8bee1e642ef85e10bb613cc48a45db81160d0c0d1408b8bbe17842ec85f7011617e448287bb18320a8c2cf85db0f3313d43fa45db8bbe17843cc89150bf224143d485dd0bb616342ca856b0056068c14187bd0f8a1f0c41d879d110621bc273874490df04ac26e815309be19fc34081770d761ba487547bb8af215ec22e8444875b07e438583ac8f3317e427989048bf31e6401c858d0116177c2f085f9122a1b6c437841f10161f1c3dd486f8bbe17840458457025e167a2fcc799007217e40d147a98af215ec56e844d15a917e62c685f88f33177c2f0858d0bee1fd40d184f7007624542fcd1db0b1a16542fc917c8eef1dec3cc476985463062277cca3089a3042265cc61089a3022045c5e10bbe094426588e90116167c277802b0e8a04ac3bb47458af215ec60f844d19c113be277860b8bee1cba277c5e10bbe094439b87450bee245437286bd144e182c3fa816709dd182e2f085df04a2245435e87370e8a17dc372808b0b3e15d42bc81470056067c85385310eee113c004876900f9022e2f085df04a216342ca87370aea15e43a285f70c1616843d4808b10de245437286bd0a62113c23a90c3120921be26588e90bbe) (ReplayFast.packedGroup 6 0x263e02d898e971b00f40474441888201ba5c3d18700f92e0e21f806e96fb0e4450c4203838a080a4c8c45109fd245624e84a31c451d263a587490e860e1c12989150e961d2409e899094f3154c53c4b778eb22a3a5b4c0ed00dd2c760348b1c932f156c2a7899696bb096c12f88ee861314dc18442018eb6080249fc93f14492d662f684449677169459d4b4d803a006400882971ff601ba40cc81908b129360bb817514992cfe495825712f121565478a6f0bf6215259dc5a70c912c763a5873d0e921cd458e4b35814602841294b2f82820ec4188422f8d3a10ac1178506964f02b41294b1da14a0a6a568c3ed0e39036610480d8956f0c1c4728241070508a65688ab683ff219c11487ad03fd2c6602f8190962709ec1c34b0f8b6216d43244b099092454c4e84b0583ae0b12580c04302dd2bf630b862a95f309dc13d838095eb1cf439a871c8403095c2c2886910ce1e943d682010349191630b862c874f19141d343dd87ba2522578cc2513b12b9677784531dcd080e1018582906302a416241c9839220c423f4ac381d205fc21586a115852b7656e853095c323fc1c889ae95bf04ac073451589ce145256ec4e1171d23c61cf88f0910315bc4404ad98eb2161a56ac0bf12952b468338582959f43242c14ac9831e0e1a49dc4ef09fe11540be492782fe1412440c3fd110121c6438858489df13bc49d8ac91e05080e833820290eb014c605887500f505f60be892695930cbc1a18ec2958743a425947218e4222fa0d3d045034d2abe0bb8aae95830c1c4724abd82ea0da255bc25b07a6434a0fec14b03f92abe2158aad8d3a141a554c75b0b0d16063ad8580927713bc72344ff89fe24ea0fec25703fa0692552d15315112a8e2fd89c0845f08bc2594aa198c60daa54dc3eb0e39294622b84551dc128ee22b8d6e946f177c87f4a3580761082519c135032121565488855148d27e61dc825293831d6c6a985869327446c0d249918282094a4c7c5e30875263627a84e71d3204ac7eb4989805a19d422a8053209d261e0c78384930b34c46f284551bd5260632384cc929b47f43de49478036023a3fec7fd111d25160a089148f6300cc81d91ce8447071c3d8912882fb05f46aa832b1af9081e1d7835c840b08141118206928700dc7f342018452080212cc34304b1106684c911508312386470838d11bd24fe4968391152924f61978e3492773bc471f832f1d7d1f4e05187d29273076c1e4493180a22232493c17d1ad124666cf8dad08a236621fac1db03a20fd248bc06b0a22112a48ac3b1062d244e3ac890584be161a461c8c313b123e676488f91ab51f4e10680d08f9f010c3e7428f8fa60a3a3eac0130fa9240e02991cc91f3114c76548f18e6a1d0c34786030dc921563ab885491d70ed416348c3871a26fa45fc42b0a0d22ee09c8314916f04d40b748b3a01601ea3e7c2150f9e05ba454c17b1369229e02891cc913f04fc272440f881e161a44cc29307092236017807b10e741c4457486fa156161a42ac69f0c961b0c41fc8a111112056404855085df0bbc32447ff938a0f444ed47f5814a03523eac019011d0a36017845700a2329c146807a8f9712dc83247bb82ee431a3d9c063089110c6218841c8f53101c802449b805a126a330c275122d194e33086528f33102c67447878b822d623b4c32d243d1d1601b8cd88e5f0cdc650422b87aa08aa382c405117d12360a0848c83cb00dc0f246ed806a240a0a4c5c30291047623c811c8d3300c49084679806a23e223fc0e908fd07260e490dc8bbb172c2ee4537831614da208c6af082119d601691728cd300ec3e5466787ae455a32ec407116d190e13988a88c1709bc44645f98aee3fda2eec03b0839176e1f783f7039e0f222a8c5c30aa109662e582588b43170c911459f8bca179c3a645998ba240821b4c69f06d1165e03584468473090411c82188b2b17b4224453d80ce094a29bc297070913fe27f832d06563a3227fce6306863d82277c4ef1ed60d0c73344ef865a0cac74e44af9f7a0cb47ac449ba30e01e2246c247048a10e63368316882b15ec0788252882313a48a543ad893a14d4164856710ba20fa1d3c6430b790a8e3a9864e84b300ec4784251814a0b1a101c25b0405066e3ac914882f71d6412f910b22a5052622890c4826314d4250898880ab04ac8c040038bee1cbc27980030ba62f7c2e284e9198a04ac01b87a716ae44d464f871b00aa039c18d8337065632144758c5c825f19a434c40e7806e409c141405583ee332a001c5f70e5e04bc02a80e7000611442e1804f007204ac20f880b10061e7c3e3887b03ca17fc098814f07220552098cb3b03ee2fda097c05501ce000c22885c30bee04bc01d8149169a0034095841f226a202c63f87c7050214fc619412f81ce2cec5ea800308a2013c2e185f7001a00c420f880310f617fc2fe87570d66202c3c0880110761d9402a812b0cea15ac568812f15ea014c63e91c10872473431d8195033613fc8a480e1113e229c3db88730a7a197426f405581ce13a402a8b69026217dc0068031000611442e1841f10161f1c018825081cf000c22885c309d2039c3058039083e202c3e3817b04a32fc40f2c337050505ee073805509d204c614e8c8c81cf17dc397817b0072000c22885c3083e200c43d880710be202c3e3879f1002))) (q (q (ReplayFast.packedGroup 6 0x2c8c43b8ce708a20aac03045d7889e15e42bd845708a601846bc8ce688bf022c2eb845f16e213e616682d1188a1854656445f8116175c866430589f22ee2045c08b013b31141668da6811734942e486b719fa36b46e080370686022c5b88097013a332c87086ec813b18741a180371b3636742e4826f19c61adc67e840b0fca1d8c04e88b51846016c02888c4813b0e8c1d7830518d9022e6928dc10686366c6d686b719fa102c6ce85c9014a37946f58c6d1c3a1f9404583050bb2117c1d1809d184538761a180370b92338a6f5c0a5068600dc35b8cfd081636742e4826f075e0b1c16086090b5e0b9c611845f0b46338a22fc5790af6013c2f1806119ce117c2224de5814a37040a38de518da23a427d4de59b8234946cd8d9d068600dc2e4850307460fc41824dc19b5a37040308de38b9a46626eac6ed217e2f1a6e1c5c923a62f1a6e0cbb90bee00345b880a5042a046c88b4dad995a0b446d3c7a716e1367e2e6862a8cb70b2c32d4d9b825604a46cd4d9d8cb2195c6cdcc6d11d23432147cd9b0b1e163414782b89b373f9c4a687bd0b261f4415c4d998b8a19d487e8c52929b25347f34d8f84b643526bcc5e9088907560ec81d49ad7136c6614a4592520e3c5224d578ba618a237ec1db0e020f12209c4130ba6355a0eac1d5004915360ed854c8df31be437e85bc9ad313845594d678b921c2c19f8bc69ac7171c33c4d138b8e344a6b0cd0103ee208c42f85629ab3186430d85469aaf186c2de4d53806a340440e841c88d711ac8cb4d498ae615bc04f8613091d351619d8786811f00fc0db808e9a8340dc2474d399a1e330a698c0a700860352695c0a701a9347e21987650f5134561a191b49a0315cc2b78d008603196419683009a27107c83a8d0f8cae15bc2b884d8886715cc2b884329a03025c2444cf783ee158a26dc56f0ae204ac26d4cf38912203442d4ced8baa109a674c02900f514e62f08051100214e43e4912c8a0f2aa4888850699c3100c354874c996702c46594cd180da334266dc6a70dc933667ef829a997332e41a1832d1cc133163dc84f504312b967998f3708aa35c256ac0c115a929466628a5115c933462fa8448998b359c6af84511ac132e671e832f1d7919be2e4917a8cd719bc335874c996b0d0c0734cb189461542332c6650cc61d32352c6f707911a8e35286a30b79094630e8250955b05dc5564ca984ba44aa248c491097d32966d7832f1b8524f649e8eaa9947099410c4081843202d4145407f8102000403f4805a062159e402856690af171c42b865911d932862228b59193f17c43a64c9781d21cf20b0c59f0c0d03ce0b08159080a03cc12981cd21d9323684d82f098a30a746284c898c7a1942642c63d05ca1f7c328473d8c7a193c3ef82e48ca31d5c39e422f8c761d5c2fd86511112223c424822e98ff06140df4c7b9f3e3ed422b8d8e829b00dc0a64c7385560aa40df4c6f84ee16cc2d69140845f20dc1174c6385e20bd2630c5a50b5e18aa62bc6190c55314614f81be8007000c03041578b9601520a8c157000a0542625d1ad04f91d563ad8755152d188601591fe85df18841774aa18dee2a825bbc75716ed2af61c78abc9163190445849878d5e261a3e5c61f0f952ca61f49138956b11545944595897616521acc3590e360d72245c48b156930f676e8e0d059a3cba61cc55314d921762b0880590ba2012425c5cb0076212a619cdc1059e3a7a606cc0d05960b446f14c05980a371a615c1f702aa002c06345818eb6421c2c04c278eb641fc3274c1f860e42b22f7c49f22d90bbe2f782ee9837171422a805316b930662f684bb0c912cee59d8644982b34e42288d4097fb2ff46b24c1188ae114c7e64c0f813e343a606ceaf059e3722604c2d105963752603c2cb1a61301676b849f1db1300e85a8cc697fb35a46af8d2f1a8a22b46ac4be5859e355a5ecc5d50c892f562e38f02979719643404bc78cae1a0224dc05109352efe0288b5d805a413c1414793812a0b343c94aa3954625e259fc97113960f4c52a4af195e223fa58ec477055d2a8e52e83d313a929061c78a4095430f9c1e345158a2a14c254dcb5d167d23c61e98a5690ab0acc171473d8bf6194234ac5c50f6108a62e5916c83ff047c09082f30c2e18b42e681ff073a2c7415741ff85e6185c3168b3b0976130c26285cd0baa1a54478811b023e1cf439a8a9b0c6a2efc3a181ff055e0a1c42a8b5d0eb243945518aa104522adc524485593aa2a3c53d897914de030c2fd8d411c2a160e2298e1c83ff2efc1c4839310aa2d743ac90e514fa275c4bd85830452030c1f381fe978709dc1574bbf925e2a545488bb184be2e9a5d6c16b06c108a653e89d712f6160c52f80c304512e9e3ad90e48407096c06182028b0729f42ad897a83ff21545ae85830eb221ac551888b174e193c17b897b06be051c0ff4aa3925a2a8c4904ba790aa097c2c1875910d221ac3f5888b157a193c5244b1d963a32d25d0c68d0dc92c162f090fe8f630b343d8486fa15a2c14851419b8eb221bc0cd4b9b848209240598ff89723187c25b849296fb016c1484acf82d6087a3a8c75120550f461e783d112fd238e0be84ef09fe24ec43a42038ab6080a0ffc25f0b0607fc567440f8eb21a7420748df96fa2482469c8df11c60e4446948e191c2238a58ec1851639) (ReplayFast.packedGroup 6 0x22c24cfc49f1f6123a676a8f29059a380a472cf631be6127c7ae43f3848e1d32164c03b0b9612741f982c891b71aa41c048cf901a200437648cd839e0f02465c5cb0dd90936198824c918b09bc019809721ed226e8fb889a8ee7172c3b948c18f0620343eb45398a72154243bc5c7239921ce439807c8fe714d460e45e38bc62df22dbc63d174d16062a785808b5716ac2db862c88bf18f4613442f88be10ba3f8cd35180e34ba3f3c63b174d0d3e47286f7069e1c723f2c0fb1fe11f862e38dd4840f081c1b047c184c6450a3dac5d30c590c9e193833f085d0c9e1938e49065238da193c32706823b123b8c4b5198d07160e2855b07a6030c6c7476b84b6154c43847698946127c67c4133997204ca3b3c6170c321d32384c5cb0e111d461bb89f88b4f169c6934689949224b41c58a248d0b1a1434485bc8e1300ec8e346b7812e03220f1c1e3024e0552333c5cb23bd069e0bb81a71559196e2ad8c2684c3098456c46418d3a05dc31d80e1096220d4282404f8cb20c8c02746278d5e2b2230ac4570e121542099c1331dd1182e8db8c0a8bdf17d414e90390535175e56a88da8af302c431382c48ad702ac25c849489f316c42d4860689db2c543e24461895631f222fc32d067e0d0c72f442f885e0cac19e8f56885f3a141928e6887e305d46168abc8447155c11143d192ae0f444b740cb812e07ec25080ca86d7202c21043058cda0c62181c6570256463a180c5c9244d089625a845b198e004c67641098b9619e2081c103044a042217fc3fd02ea1eda17ec7d90fc10bee02885c308ae473217cc2c101522c9a15ace271e8e0b3477d427f8b8a09fa152c61b09310a2630086030b79085e5198252826732e47ae832b1d0d02762e18bd4811700cc14287c1018901862d785a70c0d016e4298216800b2f6c201800500c2016c8fd8cbb00660a245ce808b18b245d41a1809d1355022e0cb84030656022c09989aa85132f6c8fd80331976018402d8005032e09c42008403223e31640458133119626ac17d831f19020aa41538ccd161601443b38c54826709c417e82f905122324625408b880610144cf82f91341018604591fa80b7100c4df813318b200145ed819705fa0d94640805b193a0d441a98b9d0516334c01b8cbb0c161ef40cb8271080a233c030405b800a0e9402d4133863600145ed819704e210042018405233e15046608033081a04cc5ce91c5069e19542da8cd30586172413e8c370f7a0a9415a89a4854b100c4df413388060c6c4df809d880610048cf8cc1081a2f6c0cb8541006632ec0958271080a09f43de80618ec60a244d2400597b6065c1388401080610140028061173a0a2c01b8cbb0116268c4668289013a0c6c13e87bd0ec604a40958c59233e330204ec0610516022c5ce8bdb080226b41958d0280c3001420089c5032e1004030808b193a2d4c2a0821518b20fb41b28351190100162008403137a022c2a0828b000a3162045cbdb016a46448f84005800a100c20089bd00c232745ed819701160c6c1ab82ff19a61f9c3b48fff000200b41488b0b0bc20aac666408b880610044de8061193a2f6c509831f065a32049108cd2800b100c20089bd00c232745ed808b18b204cc094800519822e74640835114260cb42788cd28117048c2008403233e0c441a58cc102562e72002cbdb000a10042018129063e2e74509835719a617241f8830080c32f6c165805ba32230da02cc40108060d1c18840578c822b0a027c5e106ca17fc43c87c90fca0a440048302801b09cc04a876280072fdc3d3804f164615dc2bd809d1996000c67e84930b4e23da001c04f1646027466580030b8a3ff4030400396e2025c0278b23013a332c2308ce70066022c1378fe7001a000c02b8d24801b3ff400640579b3a022c0198fe70f86220c3e2879d0f7a20ec3e88097081209bc57185750ad615ec6cd83430ee2132c8c081550d0219bc02d805900ae32b412b81e10eea1ed411a88650fe21fb43a8836b0ed231b433388e9211e343462284dd075e10bc53240038f8a11846738409060a366c3b8805b00060a94611409d96e200cc04585cb1fce1f1440486ed1aa233f2027cb710066022c04e8d250b92367422f8cfd1fce1f14404804f1996175c20f404f811600cc7f387bd04de15dc2bd84931182125430485a71a1a004c20684270b4611bc027806088bf027469285c916e2025c20584ed0066022c13785750af63f9c27c87bd0f8a332c3b1877f1b362ee400685d10af203f422f457980f6113c82b409d89da027227cc08b0b96175c2f744ed8af215ec02880530fe502765b8809d1aa233f424f84f3199502765b8861519fa1adc6228095013a332c2768d0d081a13e230acb710816025c04e8ccb09f313e46cd830489f300cc045826f0aea15ec3b8876b0f8a1e1433a80c901fa018422fc46f09a1027604585cb0bae45b2045c26f0116117c66584070076172c30a809d1646196c67e87a716e213e40068097093e366c45790b100a2000c1508c228cb7022c35b8c450cb6483a04ec57b013a339c2bc8da4813b027404588770006016c030804f0c2a117c66585cb118a1774425880110061f2443d82910bfe0e341538c92918b1adc67e849f16e222d6052903c90ef11ec2ba857b09f22dc408a84d089f3022c2e784f88c2b117c665844f0bae)) (q (ReplayFast.packedGroup 6 0x235a0d9c1ab0366094a5d0cba11b163e6a027c6bd0b82013a052c0a507820b02068c0af198d028e05180d09b27364c7064e1d8ece16f2703cf391e8a12747a5423b848608ec10d4deb8e761cc43724de58d5e1d9a297c5130be60df40c8852f0d6130e661c89709bb309b41294dd5808a1fd265ac12b1969362e7d484571b1537067ba83431cd534d622b8d3497d717548cd46a38c0e1a8c5f54dad897e133a6d3c5d50c59369628884468863170c2184da38686370a33bc6770bfd36761b68c20837701442f091f2835b06b40dd82529b370cec76f4d938d7a383a6c7cb3501a93616603829a9b07374435e8dd29aa7045c0858252839f09940e782189187230c4d74d518166009237cc6f90a8d34ee8ca892c95b32b641c285e70c0d03762e480dc8d6f00cc35b4d278cae45e2692ce8f06863bca68cc66d06290efe1df82c69a1b1be42a54927825607dc01889270f2e0552611d00f0e4623ea0d8cdc51da207dc71c41a983ae074c01240d3808606a40d88b351846034c1048c5c9a0f02bc24c4d03880606141294c9d84ca3192217c42f193a38ea611c711166a010c61180d28b2b1d340018594946b172c51a4cfd85ce15e2673c5c1065a2d72032c06900ca094a670c05308aa3382671c03103ee40b2670c19f005601f266cc5c721891fce24e87f299af02b4129430987260c2229ec25310a622da001c0030a7930de0018c368bdb000c2f6405f8006017a369c0030da522de00188b68ecf000c3b347c180061f023a8c0030ea1085e001821699a7000c80a42f980060be2182c003060910e6001843882c3000c0b040f3800603ca59ac003166919ae001866a8ccb000c3324ca180063282666c00319b132fe0018ce098d3000c819459f8006167a336c0030cd90846001821098cb000c8a1413f800604fa604c003181131760019048980f000c8524bf1800641e25f5c003180d2f7e0019022979f000c80b4135800604d23a6c0030e99094e00182529797368c6cb84a31a75227e001866b113d2eb61f5869717592d8e0018209116d1126001853d0891078601980311c71049e09381e102a9022e0fa82d10115243e32b890e96af1efc43d91ec8ed7071c3b54839805a20e25a3c36323091e8e00f82c68aff00443d141a3807e02342bf40038346000a53cc4570ccd28ce14382ae924f203441d81b4920f00b46e148578716291a20cc5c30831209601c81552112106a3d3c0330cdd1cfe2e4832d17951cde19788568af7170c01c84208aef11443334575a44a172c86f8a348acf11b427d43ad94f225ca11fca7f12460e4450d41a3834615d453d823f034615dc53c423f8c5e08fc27b81a3047e249c0b584f502ba1c0c39f87370aee15ec38e8d4f240e08541f48a1b120e0c5c2b38bf1179e2f7c1d68bea8acf159c1968d1919ae0b246834567968e31a46328c5d021214d42b3424782ee457a11fc23f048e1e9c10c8825124f068c4b948258aee068c53c81a30aea29ea0d1c1a31aa2249a0d1c5750af6132424e84a103461e9c5ab41a388de354449384a103462092493c1a3197e128c3d38b62914b004445248c1880215d43af86f70bd91c365198f051bb20b3475246a18ea60f7c386468f8d42249a343c68f0d0e16f2065c6131182032a26bc4d718150c0e19d819f0605243e2e5890e99970c6418a834511e933066e28e03065a37b265dc3431cb932b662a8ca586c617fc8dc807c8103091411e80808a7b01ac29e4c9f90a6086264ecedf065e3aea649c0f90049226e2e4833911361e1a640c5d520b931b601d9007244931668308436989704ac26f4c4596d2009261bc393073222da06cc0a301b1196e12d865a98671d0c39a86e48d0b09bc62545ed8bda327a2d5c5ab0d090a262d582888df316ac37c41d58b56075202dc5ab00b530b62d5906a90a716ac42946a38b561a8a079c5ab01e52e6e2d58b9a969b16ac5a643098b560c221d3c5ab074d30ae2d5915a984716ac8764c1f8b5644ba604c5ab2225301e2d5907c93d316ac4f44bf78b563fea0c4c5ab031100962d580248b7b16ac2de4bdb994a374a46dc27b04ee0e5c46d4bd583ee20121f9c24507e50c9e1e583268bdf01b42f74bb9893e354a5c1c5c523a906960e981a4860300cc180409d8b96027255ec5c503c922fe1f38c1e80b304e402c48bd806230aa438c25b10e11ea601d87a88f2700cc3c9487588aa21d23ccc2730f31228607c8b82908b030408247eb92260e3c0ba88688e3f03f416d82f48d4b1a941f647118b7216b4316470f8b5a16e431546c19f723b6c1968f548d3f143c22544b384ce0862215c7110e3e1c3a185c42b105e2114259872b117d069618583c882eb1a7c0ba87a50fd622840d28abd0d82051c8a843c58a1223ca1e0c3c50782189445e46d38d8e1b4c3a6405fa21e045481a805f00ba4002386c55d0e192e865d08d8908aa3e8a5d0c45308a2364a5cec5c7083d2df63ad915e96e311547bb4991826626442774b5388a237e2593cd8308a23612591c45308ae3e1a58ac88f21c52c2e3ae8ba095c7115c79e4ad98d520e12439c02f10e52b567bc8dfe95931cec38e4ac39f8238542508fbe94cb381424e8e069493144c3584a33981230ca26bd00918a510b621684d72081284e71a8e51065a396a4fcc29b055d268e26484d3134303c425f48b18856) (ReplayFast.packedGroup 6 0x3dfe4ea8a9307be25e2224c4bd089138f601c802f1a99360671e8a1899af02a466b4b71906239422ebc139087102f62eb80bc964f1af42e08302947b112c51e8f049647143c8194a3d8032077246bcb7116462c9a2ebc8d70bad0f461e889da831b2864490838b147903e60c680f892073fd4822466b8a3619ac88e44418142240a07cc0f90881259e4b388ef071e25f246fc8df14e52dc67bf8b711b013fee1248ffaa0b702ac1294a57944624ac1c88a9093a7280c1598a568fc70b8c3f1891288ff273c4d2847f13a5125684f88f5092940168028360a09f090c037504b90362c02824c4570e1141161ad916f06c1410618b8326870b33441c2503b827a0c52646c7091ed917c632387e501f632321c2c987088a165c2f88384902b466432282f08f9b329c14687cd0182205281bc647206b03ec17850338e9a17b4358502b859e3ab2341c13d0631045e0858117026919f61dc81dc8b231a0c2c8867c8eef1ddc0a8415f82da057a813c423004910f621e84ce878f05041e34dc19b823b1a6ecc13d062d284e1ba8dd8927b284c49e832b06863c627add0271dad3b9653b817b12453af67728fc3065a3d6a4aac63d0c762552217c36f0762094a194c329067e0c947ae43299dd20ca475e4327864e10ba813cf2b0f263812811c7170e261aaa187c0c305ad074e0e9830ea03f09ec4294b0f8426083412949f5862e2c3c21c413d827a27d26b9cd7313ad40767bb862e9e271d1c39c86e49d6f0744651493d927a3ada56acf7915aa3c4c24e8dfaa033174c3b387130c55124e30f849286d71e2c1b54931828204f449883128c471d74372461f8c3e188a80bc3df1451405620186a90ecd3c4e7bc8df69b6f00ec6db4f119e223c4c2508ddaa01b1d7438e46ab88061aaa37ec6fd19653fde1dc91e706313c7601a8f1c9b6f00cc01b8db68cc302543304bb18c7a2ec27bbc5d30e2e3b8e3b3862c8f3319643cc4dcb83fe3932483c9071b963b942508dc89b97127424f8dce920f372c77184a31de914be0db8f7680d301a4297408b867a022a1eec339120d032e16780ca80bf11e402f405b8e22016a079c26301e5049e7fb83dc806300c4093500387be4252338c671200533162388bea980f0a1c60348c588da33121fec40b11890fc61fe83f0869f0f9c1a7475188061d42805c33d067e39da804c33f06523b02540ca810aba25ca803c38315f22fda5e5ced11efa3e142bb8f9493eb050412947a1803e075c3d0497f89422f2a2acc5590ab625fa4f9c0050ed20a2a4e1cae113b126a61ee89ae80af270c4f189a913e6015c4fa49db8ffe26ba1eec3dd13b540161ae83e70631400e1d98312892b02bc24a4c9d819a033c01248a99372289c45488fc971f14c42758b8e87df0fdc64e83ee9273063449c46a58d4a0fda603c197180d40061068d52839f073c1f74fff859a35ba7fecdcf059e3aca6f4c2d1059637a27fdc24101662fda7fccff712ad2d3e8c88b4e9edf0f4c4ab4f2d9ede35fc7638c1b1ee53c6e6fa8ec7059a3c6a705cf2d1c160b3476d4f4989ee0a2a799c40317ee00941298141070d30d67028e0f1c12243c6e34b4f97ae2d3c1668c3487cb0d7c1f283189e53174c9108a4f0d913c7601c8dae9b4b3c746fb82cd1d9124c62008252825f0d34097430380560c0a1dbc5cb12610be67148efd059a3d22001c0031b4a094a161c2c308060edc1da8f328587100c16182f90c4a3ca21e8cff907a10c1e0c786af060e0e1a7fcc3df07a6298a336d1e912411996332866d06bd3fde1ec83db12fd3fd6338835a949f1c5462b46a78d4e064251fc923147e293a7f8c6691b8523ae05688ea9fbf1474358866b8cca19aa7e6c23d049606fa7dfc0ad058d3ed62e68c2c9f53173431646fb928a094a361c7570d850f2637d83c89207029c25f413389fe04cc0be890309fe04cc229817c8bd717ac6664f9b8b9a2b5c63087190e2a058206cc04301b1055e0cf815682bf057c0124f8786a20e82728ce5105f13dde2bf90bc9eb306b43ea4f4ba2221a3a616c7670c5524e60668c2c876f18941db47018e0224e2761cec30a613d1e35e8eb68b4f174c2d3862a9e7b074c129813d07913a7e00c8e9e9e73143c2984f37813a04ca799c2531e530dd43a643b7876e0b0a782c00308952cd66a98b3503b938466038ccc982b149c29483a08d571aac3a6432f9daa3ae41978e388b07384460a84570b053bc60018446872f1aa41cb8b0a9ddf1d7465f4ee186fa094a708ce111c2a115469b48579446215c49546fb8c321bec2de4ec38a1613ea71aca471c6a2a42521c17b14853afe2c585171ccd1bfe15f80248cd719ac27d44d78d7a135a187c30f07921bfc2de4a3f871e28fa355c6ad0d5616f22a5c1d50a952aae28c86b08b6b0b1c2da83188c47188c3a646878d0e0d7236ac7570eb22aaa364c6c90daa1d3275dcec91da611447654eaf8d621d32755c61d0b793a7e00f81909ccf094c10b8191027e13ea731c5130e9939861da83ec9cbb0ed405685029ca30ed41294e4d8e2a1c643a646e18d9e1b843a64e3f8a1e1d3271eca3d071a29ca69ace0d1a6a381271ac38f1255388e6bf8f6d08a63dba6bbcd331bee114c6fc4d7392f60f4c52f4ae58d7a3e92476c8ed02a92b8e5728d7715c635ca6bbc45108a635da6c5c6310de216f246bc0c30182))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca412ac2f5053a17c2123c4790346411415782f505ce44220d1c393114106268a383e482eb17547e2414595b6035c88483188163148405840b3860a1d32058c0b3054e02cc154846d028a464404280b307260e248f092070c5e0a7417a82db05d20bac158835f05ee1c44602847d213602c465983a3077205d406b826d15360124129817103121ac482c84fb0e9e13540d18247148e290c48d424786d21fb4436884d0b0e1a3c54441758a66027438181df043e17e485980b501aa13543a7821b004e095418d844f048e146418d826103460f8c16b87db0fba21b42c3892b02ea291a123c7f70ff61fe43e488090f86107c1418ea71abe329c77341a395222a2c5258f4b0b0d051605982f5053a41aa059c361010902363af871c810b14a4290808d028a289c0a38b77010a0e240594085811a289c5bb8145028e021484980b38a32091c511408581660bd4149840304da481c31787f51592466430e83810b9a0212046c145240e068c04681b91e9a243c45d48e584ce3a7c15241a3816605140d183a1080618bc57a8521099e148413684eb05ea0a7481a80fb116e004c281915d11c9068e9038f4d1176068c487c47711410516294814491cb32cc602482b8c3a43c4418903b10dd0516415814491430abc434c29305e920ae2ea862d0c3619148f0862f0e223f1417a84cf01f62cba37fca171ede26ba0bdc75f21650516290814502f502266fb86671b89021638882af010a022417a90bb027a1bfc6ec47f5a0d60bd20a2c0b3179605141d044a58a06318a0a2c52117960c9c1b784030c5e09b40a2861d09f6403c37b83b92266094a0a2c327240e13ec80781450a323d4a133cd0720b60a92059c0b304ce010c695862f0086148406a80a115ea3012133c52904cd0b561cc8c7e84cf14840598adb04ce175464080450c8a3ba2133c267064e05ea133c0b315b6481c3178315062e100c88486f7227a46643fa889505d60ba42df85d50b9a009c04482af06de0dc4632874d04aa099c3a782d502f7289c27d84d50a32288c486817b143d0b5615880b503be1c0c22784fb09aa146447d8c230a6611f4130882b05aa3b9453d42d5889e118c16a8867108e161c552892a85ab1f6441482d705aa129419e833f083e355474e8ab51d1920ae54a8a910b0e2e9c4978a8b10d21cac0bb906284c327644e688d910561294253841f100e217c2b2826110d22c2447f482b905621ac2c389d48167087c0b180b29133241c14187c3110610fc44c82d11fa522666b38c34887f37a470542bf933e239448340b38a420bd410f862f240e1c4405983a1053a3fac7f78af515920bc41c3885902720afc26788a102d20092059c2f5043e481c3178feb1fde2bd456488991176424c5948f4d143602cc17888152136175456a40b382ba05a43178703089e1c4414f82a1052a0b9c01280b30c3618b42ea84cf087e13ac4874ec98526261a6e0cedb06723ee2540c9fb1502288a5e5cbcb1b373dec6e08d9b1c75370619a83331c912f2e6e0900b1daa0d0471c499d933a15545634aa195420c62487c90f1d92128c5e548a1810a0a5c0c588a0991b32347634edd8d7a3b724cccfe91ee10fc62ad854f1331037e06f83f09ef70cdc19883391d093b267648f7b1fe23e02487cdc51c0637dc4878dfca10f3a0476d83431f7102ce0e680b29b5b156c4ab495f9216153c2ad895e965f36b426946718ce22cbc708406fa1f2404411b824303ae0dc40378f3295bf07dc56f4fc58ebe41d2774c71108b6421c2674dad88b636b24a3c015128d02767e2809d1dd21704773504b97e607dc5bf50098066472a7f2c4010621239619f832511c93eb601a842110161e2c3e380c9239e48548044fa18b8a132a778c4151de13e7e4b8855514d93e7628b911c8eef1c4c38b816080fb1ddc03e47eb84be1faa79bcfa1093e3eb2580c7570c9d0ade1d282b6950316dc51241179602045c82545598ab22a02123c90d048e287a4c1c54f0ab6260a099cf370265301688384ce907f482462a443f887e3012361ca250bf6193441f86c2877b0dbc1b883bd07e6094a7a8c40107a119860148f0d1e563d447ce8f9f00a219827a9c8f509c9354686f8678980b05a40ae88531aa1267e6028fe520e6127c4cf832d1ea5421e64984be9feb3fd427d50858e16370a4aac955174d41ee83d874c992703d46494e138ece30643a642858cd2172414291770e7d359e709849d1c3e359c7124e159ba215d470a507f94fa280c2db8a7a95931ccc5644c039806353a83ec7a3067e29425cbcb970549267e4cf8e0ea0f7301c324507985f63b5a83bc09501fa022a6a8c43f097a12d46a8507593d21c72839ced71ea20cb47d243bd84a60ef46ec4e1783ea38b2709ce051c2e359c7094fc5813a17242e28fc4a0db36447d084571f6d3f4e25084a31f393f067e08e2d093e3f4a80dc6f5203642d42a381d504861dc4037506ba06e133a833cfef070e3ef610f909d10b11b067de86c0820702fc08150619b6a127c73e5009812e3ac27fac221064d3ef68048f01064a3da2683c61b1a0d24c649883149e5f23cc81b4d8f8bda16f2608cedb1c7607dc6e34a3b93f628341c889089233083c6c747a3923230447de84551f8918964e98ff514763cba182c62507761e8c1824faf9b1a115c7d748f191e225ca7fac9d31e55) (q (ReplayFast.packedGroup 6 0x6fa0eac545093106fe38c87151c9a0bb483d41af8eb621c20c2cf1b187a1af44d441838e2227a4806413382662e820c0d06d1a6a31ec0c08d8d1b2a1f846c4418198f6198422b8faf0fc23eea0b2c8d71395058e056813d077216d2099cae3059e160a076c0ad077248ac6ec405b823e046c02d80ed02c609a411c8c7280b703b40b1826905aa03b40b1826900b608e40df405b873a06bc295852901da058c6c1804904d2147407e81110f82059402d9121193e0c442d985bb11a2112c846813282cb06bc088839d053a14942948b69099212ec22180ed02c6360c10f80810a5603b40b18d8307de2a94726415b96263cca0a1cd71211e365a03cc02f084241c403c40ed8236050c388815b049203ac0768c1f021e42ba0adc11f02ca050c0b38fcd04d20e5429585250a3a056c1b085d30d2e1d820b2c2690302340c0a1826918fe0614294815b1b0605942e682a115b1059627b8165028e14ac29285290a3a1c4415788f3052e307c0ea81d7015a060c37f907d167d060e5d086d5087e3c6c5398c3904da28b20c0c52b0a5214740ad81431b06060427b82f30c5e47849038ad7117625bc15780b1215a23cc37f8ba1143106060a190af030614ac29482f323c22b5c4fc415b823e050c6c1826905e6056c0b38529072a42bc7e6852b030231bc7cd82070c3618bc903813b2009081e02482af17362e1429f820682b71dbc0a1826905e60fb42008711138a05940ad8c2b036527161fb871907da1bdc2008c7f0a5214ac7088f9b055d262e19d91bc9307245c25f476f8a4a047c3b743f58a8e1c541fa476f8a5614a41228f9b028642a429585290a3a056c0b28167028e091412083cb1b0609a463782af1cc20fb447981db03ae009414b876f04ce230c6c0894b95aa29a2461ca5115c60b342c148b991ae294419c87a28edf1b5446188d68287047c0dc8142879f27141e7894885f71fc417d8e048ed735bc17d8f2a8e8b29a44c18a6e8dab252c4f189e113be1b543b54285865a0a121ecc8f305e240dc5ac43998b8e1dba0a1c711073a050c274852904d2149415481af0a5614746c18049032603f41cc8c51131622e42e985a7240e47848cc8a130e26406c20983c7000a2c4414589f30e8a3eb453483d9121522e61f684011171262e12285a7240e284a1ecc98b07b225ca4c5d06d180e0eb44c548b9882a13220a1c1af04d214a429281430c5e132420a873908021d0456841439b0613ec1798399035e149428e8269048a050c90384e50a8622e4391913b07da3fd44d78d8f087d1cc639d8731203121be43786fe93d729442c182d11741257e7ca8e7503ee38023ccc7991b5509864fb826113d5242e4af8a39121519f6056867c8f332c746c885df13123b047598f010f323bd26d5ceff1fb60cb47b34d919ebe3bb41968fca9b1f288c6d68a1a9b0714a408885250a3a13246bdc5d50c5a19148f08ced0c3600448984d678c5e478483a4aa18c5e481c8cc8aa098d717548cc49ed8c7a196a4f2c9e713de27744f6822f13c91ffe129813d0ffd1d165f98c6b176a1d1468d476195fa31843b04d65952217ec5374d198aaa2b1251cc9610aaa28e260ac55515190fc62be83f1091525de2be83ad0ab625da5edcbdb1b6203746ef4be59bb60b347834329865241ca37ece07059a38bc24e8e2484ab1bf4290862f04aa305417a840317c9301e5848c071cf239fc73e82c91cbd284e8f086b11eed095631785290a42149c23186fd010a3054267840305ea0a7412a80fb0c8e40dc1f48e4d1cba284a37ec62f0d2e18bc1cf80850a420f9c2318255099d049e09386fc98cb3f9468c491981ae010c48c4c638ece363a62cc20b02dd315e33286b11c3930de1ef9054964718645918766980f0f646084be58ba6133c8cc8f7706e640da5cbc049047208648278c9e96c71c041b89058966b1d9c83d4b1d9aca36ac1968d7a957315b42b8857315712666603829a92c3257c4b043359332370419a83311e012c265848c1103ee2c724cdc997133525de4bc854f12ed2cbe5848e80963b0cac6f74b099db60cac7aa4ae5a0c239e2520ca41150d292e1228a4a956b44fc5e54495a02612523ffc0ad1fed074e01181d287b70f6c3ff427984f23aaa552c7331fbd10b6206842c8233046459a4a6388123162525c23716c5290e2018c368ec3413462b87611d5d09b61368331067226a46c946399f223e347cb8f7d0fc237fa31bc6370c72168a50fce0f13533cc41668ede92df2f2c45d8f4c887f10fc7fe8e0a929f1a3c0fd81f91b65243e60d8d9091432f946ae486f87b20f344b747fb88f22c7237ec9a90dfa3fe23fbc29d206e0bd2319c0130c651fb60e6821c87b70f341ed8a628fbb05a40ae8024878f0c541e383128fb7187485d46fda02e26a2347ce6b1ee207dc6fa441f92f20f644ea40858a5202121f2c8f113990f8e7fd838286d33c6c168902a85d32b947d1426d9b0609b41678edd1dbd09b67a38eb484c315544a742479fa630d20d1c2d1181a0b2c24e8de6810b18bc042871120be47842e681a31f8a133a0d1c4650fca0bd2042c521010902c630e886f21e10216042847908c6133c058824704da068c903862f05ea10143f2864701f604d413082af206a0d1c37e825484c30a74173835b208a03dc47a8b96848f021423184cf0162481c3178247068e) (ReplayFast.packedGroup 6 0x44417981210296082c129818f06ea393459d815b898614c20a5c3c900ae02c402d83a102420bcc088829d07960e2407e863307da2a6c521913b085e1c040238627013a14c42318a81089e130c07b815b0cb615144aa897881630f2402b91e1240e18bc08d805b04d61314263875f05e62cec14e811107420ef43138445029605ec0588d4f00b60e8431384c7098a13d4100813314320afc5344201935e0afc4f2414b853a015c02d83a1098e478408d84c5240e09ac1798b3b0c5e1d7c08883bd0c4e11141e4838901fa0b0c726869b06ea13d4129809d09d6082c06883ed07ea0e8c0a586c3118629a47cf815b963a080475e414b813a03f44d789cb13ca1e645288583072a128c4bf8989095d03e602d89d70ca223fa07bc14b14f5015e1e4816b07920d4402b862f068e046c17980b1053a42b412384f5013a18bc381831b01fa13ac07b844f0986300c07c89070cd2226207cc8f102b503de275843f00b62a6c38884c90a6203e40af90b501ee1d1461e813307ca12d41ca424786a21c440b6862f0e0647841a3831b01fa1314263817b011a3f141798d4f19da1bdc27585170b7e02c414e8445087e230c59f824702b5015e1e483510fd60e4c26284c705e6272c28b805687a735cc1e987e715450f26154806e878f1744213436d9292156c4ea430d83ba1bd480641d78bf626ea0c8ced71e1a2efc6c4415b9eb6056c38688a71ab905d663085d50e1e480c1e4415b82b6212c5f28793177e35c20adc84b17ca2efc69b406b80d6064209ec49d0ae903de4bb87c1151d01be07b813d00de05d4186839b06da0dbc1b881110236048412980490e22481c6ec81d71e6616d40ad430d82ea04f40888121240e24c20bac175064e04f407b805b05e6046c10f8a9b150101be09e81750e2203dc20b85d51b4e2f6490391990c32186c22f83c707360db41b782f30222046c090821f1bb21c8c186845b084601ba186c4c9134210a402d8a9b1502116421f830d187a1a964bb841e88b3272c4d289d713b218f422c445f827a05d407b805b08be0e6c14e862708da14c222fd1e10c5e175402d81830741062622f8a24827b05d431781110242046c179829d031203dc1c9835f027a481c18c86a500b61d2489d87ff0a323a7a3a4c049073e1c4484f824103ae00942da8b688d4b0e4c1af813d009207fc02d84c90d4a44ec2bc87ff1342144474f46a589920e4c903831903fe0e7c388909f1996341c0eb89a10b6a00920c4c62f03fe05d41af83930e2203dc2ea920723320a7408882f3023604840c4813d06322a84665824103ae1a9422d8b69204d1a966d3861b0992268421485d52332105c1cf87eb087e0c341f7865b0c9a222440c8f9e87df0eb453d430d80b60c343f0865a861b29a41d6848b0bf62a3a11cca231502097c48641758242044414e811b05e603dc31792070e221c6438a817507260e6c11c84c316760c3472682c30c4e0dd4129846d07de0fb40e881cb22390fbe3138f3d16c6447211cc62f0e2a1c64903805b09920fbc3528ca304722e5c4a287490a7e0e1a352c05b07da10bc313853087df369c6f28d7a82eb18bc38a87110242044414e811b05e603dc02d817507420fbc26188b287df016c1d0862f0e2a1c647ee84c9077201241f786a5172d0fbe317871900b61324903871507de1a9670984bb0a7d0fbe02d8a9b126203f41f7913b1ca23a7c27e88e315010fbe1f689310d4a3cf43d0824118890ee628d8d7a82eb18bc8f0920701ee0e7c6e586b10a3218bc6e581ff0e32016c2648ec3240e369c30d8b23134103de13584c7098a0ee4388862f240e47843af82f3167603dc08d829d02220fbc1de83270c4e02c450c89af088a05d409943ef80b611fa07bc3b90c5e09ac1c9835f022204f407b808c87731314263826b0712016c07e862f0e321c541f782f302363f7414e81110ffa2cec3708e4d07421a6c1b8836307720b0c36184ff02fa13bc49d893d0812014c03d87790ef61f243df8c5517b60b340068ea1025238ca361ca270d8628621f7c4c7098a18bc38a82f30ffa0a7408889cb07de22ce59d86e087df09ac02d83a1135e0fbc1dc893a8ffb18bc8f0920707260e7c6e585170d611fae1c985868fc31f046b2825f124217ec49747c18f8217ec53785b714011f0650685b71521073e0e783f68ca32df44ea44598bf619443fe84588b2f145c5a843b987de189c222859707723bc237dc627031e03b4129458780b626fc47f89d916ee1fac4ea40578f82015a1f7c36f061a1d7c1f7430d86de04f44fa830d0df5117e02d8a23121a27ec12f845e88ff148c1d041c98392161c891847e8393269c4f889f704c207244e347c193ae1dbe4e7822f13a11d862638c408dab162473143f187e2267232dc99b132e34621e9c9cf12ea0f4c52c45ed8ab609821e7c86f079e1bfa2dac05b08c6132407c85308b67016c49b865b126915162ad8c148a7f1b8479c417f949a24cc0bf891c8403473402980511e29052e02d83ad040225cc491814b143514ae38c862e8403016c4b98a7d0402248a294c8b30bfd125e19c8574888717b422543b98b6225148aa43959f82245456141d5896e02bc0ea83f286232ea4814426d824e0c9c13642d59f4e3edc4878eda84db42b437f415b96d2056a0c2cf1b030a364a134c0af092d081e14381970ece))) (q (q (ReplayFast.packedGroup 6 0x3cc36188e909de05f449e893b09fe1704139840900a6177c03d87790f02168c43f867681e726bc49d89ca8197017c10f811b238602ce02f858b0196086c0e582450486130410f87b9098a029c877920701663e72065c4c1098a029c02f875f07d21c5406582451cba0bd406cc7e5206e191c71f88f281971304262858b04322314128808105ea1f942ca850f1e5d029e02f858b0ebe186c7f68219043623143e580a720ca0fa490b87150a06131425c88a50102094c3a6852501963afa058c36518bd017e02f84f709d617e459e88a30162426c10584f50a4a145c2c58d4f172215ac2629193054a006430d8e671c9a099c065c37d0e0a0bd2058c58b1a0e0872033c21d039a02c202fc16b00be06e403385230742100c08f84f700ad019e291806702d6017c12a80cb09ee0622065c255232606e41d0837505ea26047264067a3c2148c1d684f702ba05a427585170b1614840b5805f0372036403384f523261c441c4857d0e06077c90384cd10b2324c29e82530032082c2818af5097e10a4614806d01960afc4838395144e19a40cd80f28197032c4ee890111ba279c4f7825d00ee069a065c09d02e210fc06585690652217c01792188197032c515419b813a0afc065889881e7075c4d840d9842a246427b87410119019e20089191145017e02f81b70a460eb40d5805b0e220bd40798295055d017e2908523075a05ac27a875f09ee0364033821503361c7456487410dee175c02f8f4d079a3b1c7b68d7f14f23dca06cc16b0a4613dc8f083ad09ea162c3af83cb03361c7456487410dee175c7f08a1b0a2e05a41cd80d91e0a0f341de8a18879b424c1c1811b03110e6e3f68ad5200e424a033c16b240e228c42c91e10a460eb42c58067080640e41cd891711e60dfa1e4c9c315aa27321cdc4f702d213d41cd88df047e0e541e48a270bf628921e4c99f1172082c62e91a287372b541de8a6880cf228c29183ad02d613d428b909323c20e6c1de844b088a23cc00c8067098a12ec25243bd91ae0a7c08f830d09990eb623b83a3a3c22b5a1cdc18d1295070e38889391fdd066e3a1874b1eee2bd2071c03323520802007c8fd04be1d642be86b31192231c27e869d02ee26ec57089131152141c0cd87bb081e457c43285df0b82195c22a8053005604ac417885101c61de43cb889300f640b45e3855d073631f453188171026003c42081c31896121c86b439b89aa15b4463863b224a0fec23e89ad0a9a26dc24284830859038e095802b0bbe1d9441d86370b4631f4625848301c612c21c3c2cd1e4d0dbe4838ad506721bf21b6c9d514f6030c4bc435f8d4a242a1aac3f109150d1e08f80f8861b17c417a43058442457489342fb855e03e417a42f988ce134a161ccbf0d4d09ae32c812911d9092641a88b08323186c3da4181863606046ae8edf1d4a1fa402888768303199c7d285c90321032e21f862f0e06060406581a3120d04d609a8c59042d091e6db8f1c84732d242518c8e84231734351420180663f9a0fec02d170d01ae288806a8153464c05441638bf62982059c8a50ba6133431791e11eee191434f84be8153095405980a90ba613443fb8697240502ce054835506a61c4436d83930d2e16242e98afd18c2145c62b407d805601f2054c25509a6095417a898104aa0e7c1c980a9099a0bd42c587f701f618bc90391e11cba39345248252815309540548589073e0e4c332835f099a1fdc8f085890b16187485d816301660c1412986d50d61074e6d480e51a7d062612484cd0c5e478457a898282ff011c67640a984aa134c05487f704aa1332065c171019610fa0b8c7f111420b447ff40cb82e2115c2ba802f05f23bdc70a8c3d01963ad20b8cc0d0cc234d2054c58909ea06e41a8861d0c5e1c7437b8fbf058e006405483931d7d052e69f8e2d08aa386a07cc3c900ae0e7c0e980f9023605c4179839b0a4e18bc3ae90b323c2481c45d8265105605fc29181890c5e2ca43ae90b304ca087468382bf14d227340a5862482ff17540c1417180ae0e7c1e4805b0afe18cc07c839b0c5e481c45d851b05e60444090913b026a085c856830c81f3015c28d83890792051c02b839f03a6016c100862f073605fc13282f30416044412981710a461c541f4821109ea149c07c90f100d6230c27586e114d229c42fc863514da160453741898312286c511854f1441074e30186cd0dbe3b8a0bfc057073e0f2402d857f0c6608041e5839b071218bc90391e107da1c5438c88bb0746146c0e9809d05e60444090913b042e148c38081c115360a9436785270dc22a04709863520fe08e4461817f12e2030c0fe85b2847303f41b6879883a7016c6d380470baa18740e9816e8403085408b414b80b60f3452e89ff123e2ec452f414380b608e207bc18f0a61015e154805681631c443ee405780ae481c317811b00b60e840a580b104ca0a74564906681630f2402b812100b60e840888a43008e0274013829d0c660bcc89d814b0162481c317811b028e0e2407e8ac904020dbc6ec83a311ea099c0a1870d087e03dc483839503463f4c17d40f7887e242c07b83ad083d050e07e89cd120e0e547f387bd0fa2091c22787091e22183c0a142479396275c2fd89d8840303f41c390ad02e203e4386886f187a1dac17d82cd20f235720a5c05700b60e8405883c90c5e) (ReplayFast.packedGroup 6 0x1cc0a6406d9d6201b4069829d1e1101b603681cd1e8501b679081171cae01b479a80d31e1203f414f8d75036613cc7a241b38d7a171419b8c1b00fe0c0c79d844f078a3cfa08bc06d09ea3cd2036c06d1e76045c22981b8822f06e40368f3b00a6046c6f385cb01fa045c446406d88c606cc0698f090bea01b43b085cb01fa06f454f8a9d0eb6047c6ba888d009a0bcc39e8a10839b034c1508f08837b046c08b8de6836706e40698f0908ae0a847a14157866e055a03fcabd033e01fa08bc4a31e81034e08f82871aea00b406981b31e8a13cc79a81170f02202c08d8de702123d0208bc05101fa01ec227845308ae3cec7a185e90b9e4792069cd75039a06f4069802d00a203f403d877b0f7e1de43e4805b244a0c6c15482f31e86045c5a38c54837b113c0de8f430b9e1b6430385e91e76114c06941cd987e03e20dec45701a506e608f8d7483673c8407e81a70f8a1dfc78486211cae202427a8f350236379c6b18f40834f172401691d480ff22ac03f41178bc2171401680510bfe21f417a877f01fa01ea069c4f31e6902960158da28143314c8f68c7d181619048e0405d88c63342012c05d0f8a1e243bf87bd004a3c2c76280a101a6175466291991afa3c640168051014a03f408d807b1be6113c04a817f018a06e473440a5998a35f42ea91991e3220340798df3014a13340bf84ab1cd2045c7b082251ec6303c2508f68822f009478580511d8a00b4204800d02560732052c0d31d8a31e463a845b08de3d847b58117014903ce90e862f008a1ee46408adb17b203cc77440a1804a069c0508df2834f3d7402e87c510123b142e586791ed1017602e8f6b1d8a06cc6f98033037a485413e8f5d08de05fc7348337034d06f602e8f6b1d8a06cc6f985cd059a466478c41b3804a02820d3c2a91e9d028608d921d0c5e05d402f87f480bb009476285f700ba034c7ae9225063606cc6f981a7014235f4157811b03ae3da424e8f6319de05d43fb40a182360a9c01e831b1d8a31dc7a78f4d157a1f4c73487cf03d6028463441a782363b14227845108ae3d846be8063171a069c0de81fc836701740698f5d1d8a06cc22884571ec235f403182a7034e07f655e8f4e836701740698f5d1d8a3da425181b3244a0c6c01d80251e1617842e2841d1002200c3e4887b2132075c6be82a71e9e2af41c68e690522012c85e41d79d8a00ec2e2841d100621ec405878110021f240128f0b0bc2014429c8c55194a3d3a0d9c0251e163b1407e811f1afa115c1db40d39d8a034c6f982cd18d63c62069cec5023601143888dd5114a035c78c885305963d5c10988c480bb3b142e28c77242a19d413f91730402250c7ae8d7d0636009c6f98e69022a11c4069805d234505d612880d7165218ba0acc05308a633a2012c02505423daa012c02505ce3c6416d8ec518f231d42e2829f1afa0a747a781591be6075c16682010f7a1efc3e8887b0c860ae47b185930c2218340d9817482b30094179829d1e9e0a7c6be82e71e323b140ac8e6903fa0b2c10a8f5683fb009414f8d7d053a3d3c17981591cd208541ad8f4d135d0566762819f066e05640ef80d682eb17fc0ba85fc8367115c22a8f5d044a3d820bac7570d72440a08bc6750f7a1d94016826f00a626246cc80a318fa302c08080ff0eae1a740bb8b15109a08d40498504814b171433a845516ad028e2e2845500a607f2012c21b004a39a41508f6b1d8a0a741398f4e804b02940128df303ae3b1401982a11ed6171408b82d1059a028c7ab8f19076a15e48c68f63237e06cc31981df16523da425080c70f16202c37681751eb906ce02d82f4822f0a7c6be91bf1d8a0a847b5898904cd029610d831b05423dac76282f501fa306c13340a39d8a0b348788f18804b0afc012829d06b500960128c77057e02940d98f57022e39a405181f91ed106ce18d8117064d029615f80a5053a3d32052c1df05423dac7628025053e35f415f8f570146082405283c11e320b2c14e8f4f06b606cc61089ab1ec236641c788fc8367270c4ed81ab8d52188a051c29f1afa0a847b58e6902b2067c14e8f4e804b0afc1508f6b0326009473483270146077c10d81599d8a06ac8da40a380b6035a012c05b18ee010c01280a30366445a012c159008609dc63b82630412019401281b3814206ca0acc05b02b2206a15fc215053a3d3c14f8d7d05423dac7628e6904e72af43e2877f19c2099e7b085f500da17bc231844a84370a7c6be4215842a48720ebc097012a3d8c67e8f18839b139c7b241cb83ee05420dcc1f71ed106ae812815080bb15fc02e80111496083c62e41a79cd2066e08f90bc831302bc7ac4171842611245874091812219d20b5cc0509a5043601282970631032e02881fc814f0f643f24081a40e3e7202fc0cb01661d7c02f84c70a3e14b412a920723c20bd43fd82930d62081a02fc05f01e6032c38d80b3014e43bc90384cd0102162c7ce84fb2242043409f40f381961c6c38a83eb07d202cc02f858b0ebe23142368bd9198a17542cb8241048a12341f984cd240e478428b85230a4a2f3c35880f30712237c1bf82f312760a1c5138a1d147628940aec0e9190903ce059846d099a162c4628cc50196083407e875f17b21c541f9869b1b4e182467680270baa09148f08bcf0a460fac1f4848d1cba165c38d805f00de)) (q (ReplayFast.packedGroup 6 0x369c02d80bd0a6203bc48890f11536020416280ad0af2007c009883123221c0c89e825300d6143402b84fb028e22dc1f3834f0e9e056c2fb85eb02ce34ec71a908b0c99059e18d80fd0b0e18e40b38e2311f20b446bb41678636060404481fb12e1056e0ff89a10636016c54d870301fa056c79688d70c7229bc538808903f625520adc16713d62bc205ec081122243c437b861d058a00648c8875f098e361405e82fa8103187416280ad0af2434400f90f101de244402d8ac10c66056c6d3808082b724446f1861d058a02b402d81b30356056c56486af013a14c20adc91121e2187416280ad0366378c0d582af1062056c090875082b7016c85190390e32056c10341b39222464407c40ef84ca18bc077913d214243c2077c1b301de016c317919100be0994488861d05721c544758253031e027429882eb1ddd06ce31780ef00b64644132861d057223ac1f482530a0606cc28982eb1c990ae6132861d02364512148c61d23222dc213fcb4f24160b3c5e4427d8c2e192213ac3871da509ce24e857a807b00f40898d2a83430e4c1ae40a393d22f3a034c4b50f650176051811b1b7e0174743811f1aaa068474e845700d229a402e8272834301a45e080bd8b9a1c448f08645022e334c303406988ee028c903862f0986046c6df811f1aaa048408880fd1c922f0474e8275017a0b341688e5b1d0a39748c682ef1c9a094c00f8068817b3a744c484631d19028e724805d1d0e09fc6aa827d014636fc31782d5240e113c23b82f51d3a09a414982e708c60514746802500a60c7c0d08c6c814709fc6aa8e4900ba3a1c2e5803b014617348cc82911cb63f9c3de8765101a11dc02e8e87099a0a8425582b91c9e3a3422986ea81473a7402e8e8704fe355422b80b31c9209d413e82f510d20b9c72d8463059a3a340518c251b3102ce31784cd09a602cc05e427d84fe355473b82a904fa3a7213fc47905aa36fc13f8e8d05f211e48f0851718510b5690e862f057f017c269427f80ba3a1c1558e9d08a2392474d84a30bba200440588030f921f1c43d82a71cee16841558e9d00ba3a1c60b838d0bc609fa15cc05d1d0e12ac25a8e95093e303a02ec05d08de0ae402d852509a50ae615c805d0b3236fc2e8842700260aa473b84d309920afc2d785e50bd2268424c8eb70c022b744b38a3f01862bc215fc05d05721744269811109920ee430342b980ba174429191e10c0d09e629183a280bb01746628d5480bb3a740798dbf1c9209d415c86750f7a203413c84551d1a01741128c6b1d3612ac74a8e5b0942303a13cc27919023a5213cc2b901e609e423689dc857339242ea80f31b7e0a46166829084f309e46df4291a332396a13ec27d1ced03ce08d80f284fb0a7413e427f853e393a13ec2751c9109e62508e9a84eb393c2e28275005a1784028894d05b617dc0388bc105f509d6727827504f236fc1668e5b0c3a369c74384570f9a1c7c1db42798bee01c413442758bee01c41348dbf059a396c63582739d36128c74342698c5e046c90e805f09a609541574267896a33ba0d0ce870b863a6c0178071089e2f042ef805304ce39dc1348dbf0342414421b4269894618541c8884b1c910686029802f04d201ec07084ab1cee06842ef80b519de3a5424e84ad0c2a10c435f810484d3014c2ef85c30ef21e043b2880b086e32c445784ab1b7e12746778e9484cf03e412a426383a63f5c22a8fc682cf19b46c081670d2e0d741b084fb07ce467a130c68b0cd5036e4a482610bda036a10dc6dd0c0241d4086421584ea4742109c4770999076602d919283931d4c1f04039807205548448420830b174c3bb410d8b9a3184086860682df1c4c20985d304f20362051cd5501463a320a0c3db14521c0c4ed83d5142d04de17382ae821b1b743658fb481db04dc62c40eb81d6072407640eb81d6047c90280f881d7481c23b8711023e0d84157813902da03ac37a810d09d61522086c1db03b20432075c13902362b3c23b8527023e113c15780eb0cfa148426182130a32113427a814081d711dc08f80eb055d05066a7805b15360c6c564870301fa050455b83d3186a0b547e983ee8283016c18d814106aa061456a83ee828310fc578863881db11dc2939205240e046c10a8237048605046ec8fbd01da1c8c0b782138a3223ea0b7c11f0a32159c07c84c700b6113c0b7842304360d54485835f042607f41e4836f047d086e19a843f001d0856903811b00b614648b48c2308da13ec3198859213e0bcc89d41c98c36130c1348d4f18061254271902e830b38d44b38553148903ae08f809d240a03e48f0811b22d2146423b85271592016c075909f2146466447d85d509f60bcc8c680190c662adc14d40eb823e03e490391690a420bcc87880eb06aa2ddc02d8a9b09860f4c0c281c881d703e4388805b066a10fc007835b06c241140b6830906ee03ac0908252813b130c0888121240e478404e811f08ee149c28c82af0e320a1c10381971dc21ac204ec52708ee046c08f805b01fa113c07c8403032e11b41d0809d000a0c6c1a883450cce229c5fe421385d23db20e4c05b153607244e641fd9e3632320f5c5c70d01075e0f38992839b095c47f400f944e26e400789b4837b214c0d483ec8373169c6cd41b39d3e335a0a6c287130d045e30c8d8a81a7157461b40738012) (ReplayFast.packedGroup 6 0x359a0b9c39f073a03140ef8005008e01040138013009e092c2008747080a14542739183044a0b0403d904b0162027c5da8b89059a036a04fc00d032e09c40fb8d1b1a42342467c8c430b8a195c0958613013d01ee002804700820114013800d032e09c45748b7916e62cc45af8b4116ca170403d86130cae027a062c1d902e60014027824f018905ce0028047008a0e2411e8245230608644be804f12e225e4477897b12ee17ec12f40cb89e60012006c04f04f20014027824f001a03161dc84c8801b464c02d80050ba2013c1258747001902c600280e5163501ee094812b168a46845b24079833e072a03aca41124901662e282cd0401013e2368004801b181c2f48514800b0164153807900ea0164027800d000a2bcc577824b047a1014148922115f62cac166825909462c7a03cc075016a0164027800d049608f42028319054e0d445798aff0522462c9108afb0e062cac166828480eb01640278bc5054e2ba202cc1c90429013e002802f001a01d40cb8403162201642a08f4924160a2c5e28b7316f22d1422b832d009e20e45828b4903261acc7c3405980ea2c440cb8051000a00bc038800d050e100c02c8457232603f402d807900f61acc3c0880b055e0e8418d835106a62d745bf8cd917fd01665fc91f500b21ec48eb40598946346a006c075032e0a1c02c8071055e01d48c88059032e0144002802f1622101c3a5824f07f20e2406580b102f22b9c6578c4717f20254100828f0f7a1f1416e800d0f12167407e808b0936031412b817303ad05e68c880cb016201d402c819700a200140178b11080e1d2c12783f908ae41245698bd7179202542ce80fd00b601ec146807903761de43be82dd05be1f240068785160231540bc80c5111e07340f38234819701d402c819700a200142a08f4924162f145b98b79168a115c8fa8ce680b3464406580591606072608f919280b301d48c880cb047200140cb840107f2100c15391eb160e2bcc5658afb059645cc3de87c30fa21fe41268bc500b22ba457f8095064a0e9415b89bd05760b7c1b3861113920724881424d95e62c1c8c88afb00ea2c441458aef20ee464a11ccb25054e3252065d1f50195055e23c8946819701d406580b102ae236210ac0751466065a0abc389032e0a1c09ec11f055d032e1c484031e923c4c2a0835b2126016c47040b1816a085413f407980a200bc2e185e108ae14a203ac0b100f20aa45e980cb00ea2f1423b84f917ae065c1258401047a09142018405043a2fcc0fd896700b631cc8e28bcd06ca25a44b5896511aa25444b683a521061f7c64440b180f201d45eb8bc5047a091405886d7043a48147a840b1855201d436b80b08197482c03cc075178a065c20180791e922de42a08b45065a0aa45a4835b06ca285203cc2a900f2001403a82ab160e2c0c168824d0f8a20242e58679163d01e61548bc500ea085409e8bc5000a1b5c2e5803b1fce1ef43e4847715ae13e42f480cb08a6321c03c91a1238a33740ab8ba28197065c2e584030452032c8f48238842b0b445a7413d800a01d42018401156a48943e288090b962f1411e82450cf208740588401240a0f4465540b1a3ba48148264079832e17642f480b1225901d61548005178a01e409e80750632065c125823d080610142e682912326417410a8b4516920d944df421581fa172c01d8fe70f8a1e243b487b10d6e01b203ac2ab00f200145e28b37042a04f48fa807486331004201834b223d08562518bf280eb464401a8bc900ea473c2e3836a80eb00d40cb840115e62f245ff8051012a473c03a8783179a08542758bec827b01e45e28005049608f420282ab232603f409e8b3715e61734148905d17922fcc5f3890706322ffc38d835723150c66309819700a2171c6b1888d1002113c229880d17c21f5c6078bed095614246bc413d85562f148c980fd05520014125823d080a1734148905d06323d245bc8b4916da2d7c19c813c8633065c166876915f630c41db844f08a630ec2f48ad70dae125c6264079800a065c125823d080a0aa4155828b064e172c18c82cd232603f42e6829120ba2e2457d8c3113e601440cf8078864f065c1558af300a20aa45e98b7f23760a2c5e291ef000a101c125823d080a0a448c98bc901fa00343bc862086330a2c002824b047a10142e582010f8a1e242e68291232603f482e89f30f621adc61f431586962512188c6bd18a50c261a0870b12c5027e205809f2231037e2a8880b0f0220043e484570bc201446538c550832458c06f807a86070c0c0fc81f71c190c0e70b8fb685fb04ac188425f84be2704395865e85f707e40fa8e2e85df3f4c79b42e987322e72151c2a30ea641ba171c2e305fa0b5a124c249155d0b3e3ad855b10e10b162ea8c8109ce1be2066c0cd04122fdc6a94215881a08520bac06b02e9029e07d80a6857311742cb406988ce01a2123c417048d03d607a849085332be41f142078ba6408a0d9c06b202242b431541818e363a020b3c47715ad056e28b88fa80d70bcc03540ef87da2bd2035c06b0c5d02b67f185bd05320c52040c9a1099101ae08f861d010201ac0d98fa921e2244437b900d0c3a0b1400c9191015901ae04089110c3a0b1400c919100d611dc8f0829b00af015c15740bd929e1a3c6ff81f51ce502b637b87191b0a0aba035c1210c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x15c42198875102e1d943e388790cea47b4422821280ff01cc82f8d0480e70c7c66a80731a5211ec23285cd165a33c418c8811104246646a48c4e80e703045bd844f00e62cb423388b519e2313c219881f1a9101ce18f8cd51802113c0398c4f1a92203440085dd093a348a039cc01063e33542e580c116f6113c03580ad0f5609540ef80431936017419b872f00e601fa18fc0c101e62dea060cc01089e15c4019831f19aa331422d846f165a33c4694843310ea205c40887c7104219d40608d00863f172c5dc431d8942348a18cc5730ae2014c229843483530aac694418981560622077c5d30e861cd42e6804f0dca016c2988b8f031e174c2ea85ad0236048402481b90c5e327c0d481ff01dd084e2b88a770ada145c53d42118c5e0914311406d812a025c03641a382360b520bbc11f0b9a186c8ce821309a612e425b875f0312084415286f5034503160bb80c4849705cc37a824a8007162c001419d888e111400d819d22a90bb617682f486171aac63243059d9a3b3c29a8ed085df374c0fb8f0085bf1a042e085c91dfe37447238ce31df90b0677d81f71c850ade19782b700ba0cac01242b7865a32ea154c8e90686394c1668db285430e7c58540cda36a00b42764005800a033202bc00500ad0a46002868284c30014130410d800a0432051c00501450616002818482e300140b84189800a0622147c00519ad04d6002813481b3001406c41c3800a070a037c00500dd08460028210851b0014338428b800a110a142c0050df50a0e0028b34837f00140df427f800a14fa134c00518c5097e00288e484b3001451e4257800a40ca129c0051bb1093e0028730849b001430f424b800a124a122c005203908f60028e4c800700140014239800a400208cc005023108d60028e66835b00140d6421b800a3e6a10cc0051c21085e00286c8842b00143704065800a0192103c0051aa507ce002889e83d3001436941d9800a1d9a0ebc005042d07360028cd28397001421c4161800a05820e4c005194106ee0028ccc8373001420a41a3800a167a09fc005027d06660028c08832f001462e4193800a2fc20c0c00517bd05e60028bce82e700143a6416f800a094a098d00d010903e651389b1137626cc11789b481970ce402e40c58c76433c1858833110a2124390864e816300141a340ad80d6035a04fc0050b9a1b4436286010ece16ac616407ba08e31f200cc0ad0032353404f807b003235345f58e791b6a128c74040ad803211e46a6407b800a00646a68e3b015a36d4019807b1d061c4405880c517d639e408f84d3099a481c8f0862f01661d7c381845105ea39ec0b7846b00ba2f2c6e18e7e818b00646a68e3b016239ac0568db5089e03141668e5518d639e442589111b350316227822908ea39e2058c019054e3532056c0191a9a027e089862f01ae0b5445a805f053e4424233830d099d006600c8db501e600646da807100f6027c14e8268813f39ac73c807b1d06115c00c8db500e2046c31792071c7609a44348895028a397c18f8666803338ec03d8e830032175482e8c6b1cfa395416680590f7a1f4432182db1d0212848df8694803301ec7418e7908ae171403887111d02128c114884b00320b341db888d1caa392c029861d05ce39ec14e8c1918422f2c1038d5680f7027c73c85cd20ba39f415582a1015a046c16a862f00f6181424e8181010902b673c8ae500f5027e23784f31c7601742e482ab1a9a0a8472580510f7236d404f85f7172a2e641548e81043e39ac1b08bcb12b2459c5178b5d03d207cc0cc80ff046a223c326409f8556175422784f30f720a846da8e4b05523a045e5809f0942417473e409f889e1ee47358d4d1c7601741b081a70f7a1f2404f8e81043e39ec2f1836306ca397c110830512b639fc518855707b9027e00285e915ae1c442e6821a80f735347258e3b00f6113c2298e7b0bd22b5c36b86e3179615d203dc0051c76172c6a680510bba212c439880106361f241548e6b17960e2c36b85e3037239ec2348184803338ec6a680191c9614e403d8e6a8033353471d85dd10161f1c8da831b0e22027c6da82cd1caa4634173861d0032007c14e90f11cd62f2c18f85d3015a397a04fcd4d1c76177440587c7236a200440688951caa03f404f8e7d181e12ac31780d700be133a04fc31b1a562cf400a9207032223d4820407b9a9a154440587c71c7a218c18d880310f61e0440087c908ae170c02885e11959013e00280f8808f0cc418e83331c6d0036483843f03460bbc532400583b200140278047001a065c14382af02261f5481e4005800a139c27a84f3013e003411e8245080608640588ff312ce04c482580cb00f600cc68d8d21018a3422098c00d166e2dcc5988b6516f22af432b91771a89032e006904b03ee01ec0198bbb00ba2ebc062c2830d7a349a058c04717a62d245c98c8f1932322c03d834315bd027e023800d226e0012023c0cb008e013c676800480f700342e291b0808f03140028047008201140138017002a004c008800d048a100c0b9831b084a12cc8c880a901fa13146638aa123c234343b084e700f602c40988193013e05e44a480e7059a17146234193801a2eec60d8ba282f304a40958c668263412c5f68bf302622f9a0b9c0c50806149423f40c5800a005c2008739018a077c0b9842507da) (ReplayFast.packedGroup 6 0x2eac0fb856310be201c51a8be880b315bc2b68059015a2a9c05580731566128c05f8090815b15bc2b680d700b226542b98abb00e6130c0568ab2817f15bc2b6857300b22aec25a80ab0ade15b42b88abf000210445298ce508a2114c68e8b210a3614741568ac712820e3c64840918ade15b405f8059820a00040488059018104160008191015d035e05d821f000215bc2b685d30e3618c4527861b21b602fa060c24f0a8d02fe0578ab2817713dc00040af815601cc24f84a319f5009e5fa802717d102ae00084f3015502b605f88e6813f04ec2dc809f00c102ae66480730002174c05688230156417465e40ad9082000427b84e91ad62e7a055c4a11a0101ce0398b6101230644000408f8c3606146cf407396de00040478b550ba646645a18d491046217c87a8072811f13cc000406388a201fc0a440598ade15c42b68d69156100ce2b98571131d009e04b85730ade128467980ba8003018c0138033089e024402c85c7011e000401a8bb91a2633d482f8d1117de118c66f84330eca1ea2000c44f0ae615c45b38d131a1e0004017883d15d6203c233843516b5023e03180270066024402c808f0b8e15c40558255169611dc231847916ea2d6c26b8aea815715cc2b7856d015d023e0318033012201642e385730ade15b4055862f0e06023c05680af898e130c55d84e1157102b630d847908c63ea42b882551a3a339459084d7192102ae031809100b2171c019844f177202b2048c46d0065016601980630ae211dc2318479199e32dc58685c109ae320c02782548067016404880630066009c5aa80ab173e33242508d01104621042758d38812300cc03185c7012200cc055802700c62ccc5b780af100220ec68784eb16cd02be24e8a35167100ce05580590066009c0318b61197a2eac0578cfa816f173431791e10c8a028a057cd63100220ec68784eb19e902ae02c8033004e018c05b80af00c6009c01980590156170405b80910182208c68084a11991030605b80ab0b82024442f8cc9017715bc2b684a119ed02de0558b5516c202dc403827316dd02de42f862f0e0601cc5b740ab81562dd405ac5cd1f524784322861902f102ae05580af997a02b63178703011e33ea055c0ab012e333c2e685730ade18bc7d486450e06182430c8061091e1acc0c988231906220c19d85908157171c048405980c6009c02c803301562f640568bfb1f52018430c81cc815b0d0c06e87c311061ef440685d51b4e18bc8cc87030b221acc0308cff1a923122055c0ab02fe2cca055c5d50ae615bc82b8bbd17562e047d480970b9246643048b8b091e0b34804882680b300cc013817f01562eac5c08b3300b212845db40599a02209c3e3805918d62e2a055c063004e00cc2ea88f70ade15b405580b5015a2fa40578bf4816b15bc2b68b17164202be2508d60815b15bc68a87bd107640a405684e719e902b62b787bd107640a44068d010942139c68540ab96c22ce45758d150f7a20346a49199168500ce30d802700c63ea482e85d50c5e1c0c0198b75199e3474047c56f0ada358c251885c8067018c013905d0baa2b343178571011e2d545ee8cb700662c3408f818909a60a94055817a806700cc22a887501fa02ca055c063004e417456685d5011e33245aa8bdd196e02ac661862f0ae2047c0c484d3099a0a942c5805f096e12e42a184eb047a04fc0b781ad173e145c58c834303ee0dec0d0895c815700cc2b785710cae343c3058843161a1f1c5c182a71905023e056808f16b602ac59c408f806a023c5f18cdf1a1e2104403810919c902b631787030ade13ac123808f16b633945d284a317a902ae01d808e8123127c4678d00811f114468f407fa08610ca013c11b004d01ce2b7856d093a1582013c027007b02d490e862f0e5a15bc11382330e4a15b402f90ef158a0414473402780e6018c30d8c8119de00f46988d2b20be18b400a80270c5e481c06b85bf0e06077c02f82f5206e0a4c14e8145200a01fc65c8b9f04d6316a03fc063011e01fc5de873718e1023e2b6817d144501fe2b7856d08ae197440388031106217c43d85651e1e1af4648407384a201ac03f81750c5e0ebc1dd813080c701cc03181a316f501fe03582d480c7018c66a8c6b1802313c1378095011d018e2b9807300c601fc6828091000633c4596856d08a62a7454c84c501650246600807f1a0a018c596826f0122313c8d38cf10156335404780b70176262482f8d288157128c691409180fe34140318b2d00e60b3405585cd0baa2b3469487a319e2024421940ab80fe4174682408f80fe34140318b2d005201cc0bf822500ba33c42048053011e139c68b408f89b604ac3b6407f863a01cc03f8cd5180205fc02e85d500c62cb40148d01104e46643c58c4f059a45c40fb8d2280ff018c596849f1a02209c40687c71002154469485cd233230041408c4e80c7018c0478b7a80c701cc03f8063022a02b417c408f80e601fc0558d05198a335460085cb00c615cc2b78097093e1224413811f054e1f1c0478c9b03ca0172056c1150a4a2e32055c07f00e6000e3b884b5015602bc00184c880ff30040d48cf1198a335422884330eca20041d4407380e611e4596407380e63414600844f00fe33c48d3826708b6313c5bd8cd5059a1c2203fc07f1a52300401685c5089e1cb411382330e4a)) (q (ReplayFast.packedGroup 6 0x13cc00a8fd91df63f5c0e98e970b820d0c68a87c50f3a026c10f8fb31c4e07d426581510016067c0458f9101fa01dc06f401589ea033c05984ab01aa139c1128e1f09e61174662808109ea17542138017002a026c7158dcd1a7a38a46dc8d150f86220c3e2879d0f7a20341a185c11c121c2c0fc82df0e7e1644073859b0caa37c435e800b091e37f429980d7009e02a206bc1f912c20c2418b88c11f89035622e84f5198a020427384f301ae128406c80d5044a36847798e8f1fa234942e281f71a2a039c04d87c500163eac3ce808b00f2054407e80771f16037e054895881b308947e740d789ea03544b981f703f6026c00c40d589ea033e10f809b88ba02cc25e8d7b1b4e18bc287871903b10136026809b0d09032e13891188167117415c84c8810f013c15740839b7a00dc718408188ba17442f483c70c0e004428d82e080f70d2c45d406d8122259c69d89ed1c69015e02b89771411015e2db873d01d22a12015cc971411009e0138cc51b0d009e76a846d00aa3e5c0138bcb06c23dd40fc802b1f1e08947c487b9043e256422a905f1f3100ae3dc8f9700aa3dd40fc8e03043e12844b9402780aa00ac7cb80271f32432c701805703ee417c7c784a118261e0c406883b09ce3e4c09581b4804f11b47cb80550b8a009c7c480f300ae19d44c487bd01fa1d9403d4027844a3e3c03690210b4a245c013921c80db380c02b81f70942038a02bc03311d1015673980551b6601b473684a300ae1dcc71c406d80aa36cc02b808303c238e473980331ca6020473a905f1ce201b410085c9000e0172036c7c50f121ef4406847d00d902060418ced0026394c0408d4b00aa36cc0f08e391ce619d43de87c50eca20343c480871ce201b62508c0f00da411a043c0811a96089466384611cdd015e02b8e388107020c2368e6c8107113c71c80551b6639cc251805704510156903862f010639d40408d4b01e639b408d921d00662b6c71c80052212015418b82b714f1020e23b81a2810338e41558e750b8a33140198e6d1ca611e40d18db305021f1440486791ce5015e16680331ca500be01a802f007634ba00dc01b0a4e0afc17982bf00ae02042fb83eb07d20f2c00d875d00be417c7d490ef202a076442b86890d361d6c326888f10da241448489291236243448f863d1101020600d868b0eba0e2402f81ab19b637ac6198081055e0fac132875d021e021c0418113198a04d48908eb704c102061798265043223cc0e88d070101015e00d8389007a006c34586010c06060a01ec68b0079006e1c4801b01660bd4764886900be1fec298401b81660e2402f8005240e01ac88480cb07d6006c00a80cf02d20c5c75b903909ca159c298401b871202cc00280cb07d61c640359109240e478406a874300ae006c0c5829703960dfa02bc0b30712478490380050196035406b80570482407c1bf4057813a0e8c08f805681af099413b837d10a608e40b7912118550356179800501961c6438a83eb00d64424132805f15f208f429b827d074e214c07881b9013a094c0c7838105160a7c07740cb9592032629b806784ca44143888c9d00ce087a059c389175a424a048c9fd141901c64c38220806701ac17a862f05ce1fec6f1813705d61f6c035861d2332169426985890b1600cc61489170a1e0a3c0b783bf02e500ce17387fb00d6378c09b919909a6162c02f85890122174c03882eb0c3a369c3ed87e5061a32cc37b915d03b605ec82c84eb027e06b40b7819707960ebc1f382c30066264446f82b6806718746d3806b0562289c50d8957144a00cc46989c302064204187403385aa257c2fd80b30065030639a874303b23ea2036c0fd00da032201bc03701ba1f143ce87bd10760d0c6e190290aae40b205fc337019502ee2e38420815f016c1a4868b07420dc412240ab81b21332048c7fb0999001638b87130ba600143228172808712ec2224005800a1c6c27b821e800b198c38d87110d1602ac1078209008602440858207000a070c056d1e10d61024605580430cc61d0c38885d30e261c5c345805f05aa133c56d80d51926024422040ab82361c6c11d80ab167a1d0c02f816a8157174c82e90ee8123017c17a8815052610f412b40018002037a047c0010f290226000910280ff00044c9407380020bfa031c0010ee9016600087b680ab0fac1b0403d9bd64032019c2b70111009e106817080130cdc0cf8054800f173c32291e1049e060456b4001800e000408d81910079001e0138073015600d4000856f0ada01642518007006607dc2b1885f100e15ec20d844f000600246754033804e02ec5d284630005001e03980ab0946009c05d800100fe001c5de847700131b5c047400780e602ac25180350e5a1ca42b9856f045a089c11882330ae215b40fb856310b6218442f87d10eca1e7c3c58807063200cc51a86790836163c2c6843b000e002487d80c702aa053c08387910f1a1e3c3d290690fde1f6465482e506420ccc1d582bd05a5016601380bb01562edc048847900b233940318d1d0e2205da02cc47900b2009c25a85171a8d024605d8bb7004e02ac0008b2109d2342c26d883d1082203c40383190cba339468e8465000501fe05585c300e600d4228807f0839009e03980af012234044068801017602ac51a80271701024605780bb015601cc2b7856d19f6) (ReplayFast.packedGroup 6 0x2c00b84cd005232043f2402985ea005e63585d508da109c00b801109e613d400580f30102331402d82f300de021c322905d23c2268c4d0811705361624291851705060de44f28029047e0002014c3590c5d000e01786691abe00a46e4400180760da401d800109ea369401882cd1e4a000c47485d3027613c482e86091e463c84465881d0fad000e00084f51b4a00ec01882cd1e4a358c400880d007209d400186090c363c843eb80628007358c403888310161f1c3c0880110760b3403480030b6216a42dd904d0de2417438187191e421cfc0f58f17063604e4339830b1e4600d429a8f1f09b2118c27e80428007203425182cd09d63c8c01a8f1f08c6000c79080970a6a0b242448f1709560e1403d403590761d941668c2f04de00d40a384510bbe48a4280804b113a024c255803f1ada056407f91c1020201fa01fc11f036e00fc08e847902ae1f54388886303320c6c076404b8096014c0cd8d6c80d3195c031c4eb1e4500e66b188071106172c23b810d04361c0c38c86b30d9619ec0ec86550e220a22018ced10076000427a8da509463ab4317871b11d2358c4008765101a00c42e682750072018c7668c1d09d60c12031c5cd1da200ec27a8da509462b3475d8a6880733b4423c84631ab63b2c63e84ab09d63b3c60187f31d9900c6317920720ba1914766823d183a14cc182850b15d9000601d8001198a02046408bd90c5e481c38d823d00623b440d88ecd094225cc1f583e914360adc1898379055d00c601d8c8100aa0b341548f251e42249c2738f228003015401d8da50002172c1668f250cf2202c3e3803101ba23a2018c055059a3c940fb824f0ba604ec38d861700623c5c094832b0071000601d8001049e174c09d871b0c2e00c40d88ed11b4a015475c812900720c6c0474039894600e441285c3089e027c13a403183d204ba000cda500763b442518ead012a06c400081e100aa23a405d88ad1002202c75c880d0f16031c07e803120ba018a018c5a90061018e7668c1d181e14cc18284ab02b623ec28c84d0806318bc4b983eb07d221a418940019b4a015401d800120ba417c2df85d30c5e09d4474870300623ab476881b1094620144b9853307d22e442b582f113a500c60f082a9059a218c6a88f248003369401d80551ef201a447490311002202c40687c7000203747568ed11d9a1fcc4568ecf1d7201c4611400180763de46d2805500d223a4818880b0f8e1e2c3cf8801101a171c0f0831b06ba00c417b80a504ea218c5e88ead1da206c47518ecd007222f40a88c0f024a0974070800100c61e3481f40a580763de46d2805500d223a4818880b0f8e200440685c701ba0d7418d80551d5a3b440d88ecd0fe600e460e8ecf024614cc33984e5130e1464802810c80d300ec7bc8da5027616bc052831b069a1a44034816704e901a60f080550b8615ec40587c710c63ae40d88068814b04ec30b824f03d207ba047c71b049e176a034c129007100ee6f080a51bee02cc05b905d20be186c2d285a90c5e38046e28703059637d401d808f055229e469980690aee37e201dcdc50076380c6608ded14f2196469982e900d22d4a047c13900f60d2c18a8363062e0fa40658dd7011e34cc08f852e81970de44348377037e04840dc40b79bfe37dc6f08dfb15aa02dc02a8dc5146a200440687f309d637f205bcdf71c062b54818880b0f8e03746e240b39b8a174c82e8dfb014a37fc1278df7059637d438d8afd03d204bc2748ded059237f2052c62f1b8a0b2c6fa871b1b8a37fc70184f509ce015401b8dfc81370bcc4d2409986721af451b408f907e1972045c43f0d82003a03ac5cd0c8a022a026cd3b009a18ec03a40478032015402386fe811707340b0407780aa01dc0d8408188de17442138017016d01de1a180bf004d01666978d3d1a8600dc69640519bfe37f470180371b89013671a8ba71a7500560b983b30395002e22e87b908ba17542138011002e002c527852b0516143c90382688017005422e84f5198a3f7404084e709e6002c026805100b20cfc842405980ba0bec095833d02aa1e6c3e1833d22d6218c1688e3080a313cc22e84f50102331400a84e70016013410f8019006e383c0fb8973094208947d8404d843e01440268dc7182225cc25082251db1014602e82ef1ba625cc25082251df101367ee804d1b5e07ec4b984a1044a3902026c09903f217044b98dd10942089477b400b843e10342ea842700263f740e9800b1b9e3b6c7228f011dfe1a640fa812b0cae17043cb8973107640a426e853309fa0a944798ef51d52025c24080ca8017002c843833d067e0172005cfdd0852002c00c8fb91f6e04ac06e8dc30cae17243de87c3230220ec441902909ba18fc3748aad0d76414c423400b801601747ed8e2f02563e82005cfdd08521724005812b009a132c3cd8e2d0f8646d2005c657043e3f746dd8e9905a21e9c44d86bb0d6a01544a48dc30e0e1c0c6dd83010f7a20ec3e882d1176617240f881e707ae194c7328051001604b49018e590576425c30682db011e367416e8ddc80a336ec2e4865709be137429984fd054a23cc7488ddd00a20ff2026c657081a04ac816869903c6054c18181ed16d606548da80a50f7a0f7c41d866f205213742998aad054a213c710804d00b1005622e85d5084e331404084f509ce))) (q (q (ReplayFast.packedGroup 6 0x9141258173047a1e8c1ca86f723c62e82009c4c7098a004c8f084448027003408f8005001e002c46b40098a4629f402d8013147e003400282f3098a280c53a8a7f01d200240a68c848027001408d89cd00d60002007c4c704f100362638a6905e6131c002811b098a01ac00585890c5e2cec29189cb002a08f4125800c801713cc003400994fa29dc1178a74800f001c66284f501e611b467684e7008233b400b85d520ba016425080e51b41001e0408009198a13d400b800b01e6175400284e708da33b4009800f000e3b42007cfdd003e00647808f03001e374a00fcdaf1c8e3914007c4a120ba003a00cc19f067600646e68efd1dd60b0422a807080330cec0cf8b2705fa3bfc2998535054a3bda004c4e7001213d400b80f3003e02046408018803f002400280270052007c0408fda805302047eb402781023e5200fc6570b92002427a80bf07ba069c38187c3110619fc359801f1d3200fc0cf9180803f175423980610c5100260168cc509ea005c00580f3000a17dc2e2800909ce00a42368ced0062007c32b8027017e069c8bb8786804f015402880b91969002627a8017001603cc00284e70b8a002401380bf034e1af43e287c30f7e1e74441887b0c7e01bc74480791c31009e2e2802d00aa03741a1803700861ef43e287bf1f0611f43b2877f10f611540508c1a8013009c02e85c5017e00240cf8fc908aa0332021c05500a200dc2508f8a80533e5c7e5802900b9007e018801f00aa3a2c22a8098803f09bc06e801f0f7900c60228f9101323f1a00fc40d02562c9c3b180531f09006600c84a1010638a200ccfd51d2600dc7e7400f9df23bcc5938e40800f03cc6e284a119023b32002c005000e134c05885d30006001c26480f100b6064412782450c8a010c25f40078a4a148c003862f001e174c002801e801f001c2e980b0800f00c4001804b0c5e1d7c27b84f3001e02bc0d98645008e001c316861b098a016c38891e1022e05cc02f91990d2e0f3c1d0851709d20dd41b9819d1ab201d41538019174229a450c800d00c62522007c00f009702c4018c005233200c200fc01f00631fdc266401f8152007c72e861d07420bd485d82eb047a0dd42c5816e803f478404686f70c322b240bd829d05ea012c1c984cd0fee17c407d801f0b160a1200fc05f0ebe162c018801f04b1012e05483a0808f093c10b402f8de61bc41448dea800f11dc003400f8e3618c430b83530e363ca42d3400584aa000e001862f00ee016c263800515360914363806b0d2e046c023807c800701dc035805b0c5e046c261846d0006006c1328001139a2b54068804b0439000e317846308da130c28c811b00ee149c38884c7023e01ac02d8a9b00fa013400787190e2a012c11b824301a2011c00181ff03e613ac5a680490a95000e261862f001e012c06881c1079611b426384fb241a051c00189d71292275406d81ae800718bc02d8077098e2a6c29384c3023601f4026800f00960904903846d09f60c541bf8287023e000c068806b008e0f9c18d844f241a1c0c02d82f300ae0ad401789070cce370c7e1402f94f6274c017405780b62a6c1aa8b7700ae196c53e404780b601ec4e1400f8c5e016c03b84c71536149c261811b00fa01342368519240e01ac56480eb070609040c3800f21a20a6427284fb02da3d34485808a801f18bc08d807700b6131c23b8527098601f4075806b215a146460184eb1e9a0d6c0238069001e255c181898b143d01f623684c30c5e01dc0358001139a252456a80d11806012c27580bc80f7016c179811b006b00d40004077823e013c31787130e36064412285d30c5a11b403580af0786131c002805b23b213dc57b83cf09d20bcc1ba8d5900ea00640a18b2f00c6036c006897280eb480408c4035927e01f452b401580b61cec3998035002a143c0e484c50a6100d62f38ad6802b047c03580150e86068c00080350a2e268c6408164806b0abc2f9805b0a62131402f806b002a068c00081110242481c4f289490d620df41bc816f01a22b5427984f500ee0d6407c40158e661cec00a869302c213cc34b805b0e36424c46f86af0a62270c26281c900d6068c08f8132802b016c00d87430e761ccc56480350a2e131403580750392021c03d88df127e0bcc51d89c307da06940d1811f118613d41578287002a0094513815d143901ee56480350a2e021c356873b0e6613140e480750796016c00d83e700f60bcc5058a7112f629f44eb80c300d6068c08f87110b06052c4c282c50aaa0acc533407b8d5a1cec39981c900ea1a6c03d807f05e62814506822f140d01ee03d89cb14d225c45358a550566030c171407b8c7a0ffc035805b00f61d5c2fd808f023e1c443258089110a1bbc834876f0566215457182c51505023e48f8a5b0492296203dc92f151601ec5434087a40e02b201ac05b006a14c203fc2f3140101f62db8a3a80db016c84940358d5e016c00d82f300b601b451f4025856e009419c80348063126401880a680f703a4062407180a601f2037c5c106210116022826280d30f2c1364063828e2c22025c71b0139010602081d280871d0c13f403f8102263201dc24d03a900e612d80d2802b31941bc8014806b0c8c19d8e36804b01740128321056d00c617582c70de605ca017ca7f124629d43f18a028053115429d401788da) (ReplayFast.packedGroup 5 0x16c0d5801502de004402481bc802b000c004805b01ed004610583ed076240e4298400f823e0014157812102360bcc00080110e36003a008cc61039e0fdc10581ba801f047c00282af0242046c1798c2100d6000c000800b00b61c6438a828d1332086400880ed004a286446189ae800301ac000400d93ae00240064001802e016c0048a9b05e600044eb800d93aa16dc4d24001800a046c000800f05e6000c00b805b00122a6c00680150032006c69d88bf1ae5006e55485b710d60244500888b117e058c32640199c6a22fc5514015800a046c000800f05e6000c00b805b00122a6c00680150f82006200ac00502360004007800d002e002402d8015003325ec69d8a8f152a22fc5bb8a5f038a29f200ac0050236000400782f3002e016c0048a9b001a1934447888710da1f645548e35141222fc52e82b306da0b5a007c015001b002400c8a8f0012005c00c8f7f00b62a6c00684ab12f22754549836d14f61d4c111855f001e193c151888f110e1b9c3d7882d0fb2225c8ac8205094e0b642158d4101b9003e31e82f314110036004801700320c6c006844f12f227545498a8506da29ec3a9863b0abe193c4478887105a1f6400d400d8012005c00c805b153625e45498a6f150a24ac3a9863b0c9e223c448883705e6003c504800d01d24404458828708fa2a241838a4700e6071c3918a8c8033005c00c875500b6002454d85590b0a309c43387270c7a225c00e801f0d42026a00fc2f312a500761798a0e80331d5400b805b00122a6c18d89d7003a113c54b8019120a219c4bd87ad0fb220a444b83df0aba00e489486e707be29f426480c322b212a480184ab094e3504912401d93ae005c18d897b152e43cc2ae886714fa1f6441480c3003712a433390028033016c4964017802e047c00c8353009d005e02d8017003618ba007c009001d006608d8ace801f003c547401780d6046c179800113ae016c47f89a5176200244ea4015802e00640ff8015002e085409e40198e760a8200bc1ff0d1a1b8c0e686cb0dee005c1f580c91205005e34686e303fe073437a86f70242044402d802f00420074011827b11b607741ae851b03ad005600a86e30d1a09dc0ff802f0399005613b875d03fe1a340058009023e016c1cb8005000601ac85b8b0b19b61324564920711e603c425f83cb07d60f9c30d811b0242097c14880f50d0e057c0a3806503820054461897114d229bc1018a54802b00244eb89cd12920b3c4ea401391ae00044e5400f93aa2a4c504822b14b900360158a848013145c00580130012003c006800505e6046c26384c5023e18bc8f08b3b00be1d7c2228523002a)) (q (ReplayFast.packedGroup 3 0x1ac401d40098a42001600484790c5e478400980050b9a0042002c0090a4e0014004862f0026003c8f0920700160abc1498aaa801f00141088245047a003a009c0c1000a004c1574001800202aa009c00105d9004638880a2801f0004042400d80021332005c00105e9002600084d2800700140194001816a0484088811b00d6000c00280010016047c02d82f3055e003c0048c21001a004401e806d002500468268141024e24c4466400d974206340fe40098c5e047c00282af052e003c08d82f300d60004004805b007a019c54d80350019003e317871b023e0014157800f052e048408d8bc30222000c000800b0012) (ReplayFast.packedGroup 1 0x50c5e002400186930ebe064438991990002002a001c5230016478490385250ebe162c2908517000e003400180fb014e40dc14a8293046a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28004 : (runProg 6 (evenMask 217) (s28004,get4 s28004 0) p28004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z694,(R (R Z5454 u32 32) u96 96),Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6231 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2682 84),Z6979,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R Z167 u20 20),Z3808,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z887 u20 20),(R (R (R Z5724 u32 32) u96 96) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1879,Z6454,Z1879,Z1879⟩,⟨(R Z2990 u42 42),(R Z7124 u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z364,(R (R Z4943 u86 86) u102 102),Z364,Z364⟩,⟨Z1257,Z5980,Z1257,Z1257⟩,⟨Z2204,Z6620,Z2204,Z2204⟩,⟨(R u127 Z3166 127),(R (R Z7289 u82 82) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z5148 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1389,(R Z6103 u82 82),Z1389,Z1389⟩,⟨(R (R Z2475 u40 40) u44 44),Z6819,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3359,Z7651,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z723 u110 110),(R (R Z5537 u32 32) u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1737 u42 42),(R Z6278 u110 110),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2739 113),(R Z7012 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5763,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1933,Z6498,Z1933,Z1933⟩,⟨(R u63 Z3037 63),(R Z7175 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5002 u32 32) u96 96),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1291,(R Z6015 u110 110),Z1291,Z1291⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6698 u110 110),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3233 63),Z7426,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z582,(R Z5314 u86 86),Z582,Z582⟩,⟨(R Z1443 u96 96),Z6132,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2522 49),Z6857,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3432,(R Z7693 u110 110),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z747 79),(R (R Z5600 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,Z6326,Z1809,Z1809⟩,⟨(R u63 Z2826 63),(R Z7045 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z263,Z4117,Z263,Z263⟩,⟨(R Z1070 u86 86),Z5855,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2061 104),Z6546,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z3094 u44 44),(R (R Z7223 u82 82) u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z5047,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1307,Z6042,Z1307,Z1307⟩,⟨Z2319,Z6728,Z2319,Z2319⟩,⟨(R u127 Z3256 127),(R Z7464 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,(R Z5347 u86 86),Z618,Z618⟩,⟨Z1494,Z6166,Z1494,Z1494⟩,⟨(R u49 Z2543 49),(R Z6901 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,(R Z7763 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u15 Z767 15),(R (R Z5661 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1848,Z6416,Z1848,Z1848⟩,⟨(R u49 Z2932 49),Z7097,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4827 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1150 u24 24),Z5930,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2110 106),Z6580,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u108 Z3116 108),(R Z7248 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z496,Z5111,Z496,Z496⟩,⟨(R Z1340 u82 82),Z6071,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R Z2369 u42 42),(R Z6755 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7604,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z676,(R Z5378 u86 86),Z676,Z676⟩,⟨(R Z1522 u32 32),(R Z6198 u82 82),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2598 49),Z6934,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z702,(R (R Z5460 u32 32) u96 96),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6244,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6986,Z2700,Z2700⟩⟩,⟨⟨(R u84 Z183 84),Z3828,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z934,(R (R Z5739 u32 32) u96 96),Z934,Z934⟩,⟨Z1893,Z6460,Z1893,Z1893⟩,⟨Z3002,Z7139,Z3002,Z3002⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4955 u32 32) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1264,Z5988,Z1264,Z1264⟩,⟨(R u108 Z2217 108),(R Z6658 u110 110),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3189,Z7299,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z551 79),(R Z5160 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,Z6110,Z1394,Z1394⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6829,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3378,Z7659,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z731 15),(R (R Z5541 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,Z6290,Z1765,Z1765⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),Z7024,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5781,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z1950 u40 40) u54 54),Z6512,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u127 Z3051 127),(R (R Z7184 u82 82) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5007 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1295,Z6025,Z1295,Z1295⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6707,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3239 63),Z7433,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z593,(R Z5325 u86 86),Z593,Z593⟩,⟨Z1464,Z6138,Z1464,Z1464⟩,⟨(R u113 Z2527 113),(R Z6870 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3437,Z7702,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3719,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z751 79),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1814,Z6339,Z1814,Z1814⟩,⟨(R Z2855 u120 120),(R Z7052 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z270,(R Z4259 u86 86),Z270,Z270⟩,⟨Z1075,Z5865,Z1075,Z1075⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R Z6555 u110 110),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨Z3101,(R Z7228 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z462,(R (R (R Z5077 u32 32) u86 86) u96 96),Z462,Z462⟩,⟨Z1318,Z6054,Z1318,Z1318⟩,⟨(R Z2344 u110 110),Z6735,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3260 127),Z7476,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5360 u86 86) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z6174 u82 82),Z1499,Z1499⟩,⟨(R u49 Z2550 49),(R Z6907 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,Z7786,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z789 79),(R (R (R Z5708 u32 32) u96 96) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z1852 108),Z6428,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2947 113),Z7106,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4905 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 Z1158 88),Z5954,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6590,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3127 63),(R Z7256 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z503 106),Z5117,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1364,Z6080,Z1364,Z1364⟩,⟨(R Z2374 u42 42),(R Z6763 u82 82),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3320,(R Z7629 u110 110),Z3320,Z3320⟩⟩,⟨⟨Z680,(R (R Z5385 u86 86) u102 102),Z680,Z680⟩,⟨Z1536,(R Z6203 u82 82),Z1536,Z1536⟩,⟨(R u113 Z2623 113),(R Z6942 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z709,(R Z5464 u102 102),Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6252,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2718 49),Z6992,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z194,Z3832,Z194,Z194⟩,⟨(R Z941 u20 20),(R (R Z5748 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1912,(R Z6479 u110 110),Z1912,Z1912⟩,⟨(R u106 Z3007 106),(R Z7148 u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4974,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1282,Z5994,Z1282,Z1282⟩,⟨(R u108 Z2224 108),Z6663,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3203 u54 54),Z7354,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z562,Z5167,Z562,Z562⟩,⟨Z1410,Z6120,Z1410,Z1410⟩,⟨(R u49 Z2511 49),(R Z6835 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3394,(R Z7674 u110 110),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z737 15),(R Z5554 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1785,Z6302,Z1785,Z1785⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z7035,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1023,(R Z5803 u102 102),Z1023,Z1023⟩,⟨(R Z2001 u40 40),Z6524,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3068,(R Z7194 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5011 u32 32) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1299,Z6030,Z1299,Z1299⟩,⟨(R u108 Z2293 108),Z6716,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3248 127),Z7443,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z602,(R Z5330 u86 86),Z602,Z602⟩,⟨Z1479,Z6148,Z1479,Z1479⟩,⟨(R u113 Z2531 113),Z6885,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,Z7711,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z755 79),Z5627,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1821,Z6348,Z1821,Z1821⟩,⟨(R (R Z2884 u24 24) u40 40),Z7069,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4378 u32 32) u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1093,(R Z5886 u82 82),Z1093,Z1093⟩,⟨(R (R u104 Z2081 104) u120 120),Z6560,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3108,(R (R Z7234 u82 82) u110 110),Z3108,Z3108⟩⟩,⟨⟨(R Z482 u42 42),Z5089,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1326,Z6060,Z1326,Z1326⟩,⟨Z2351,Z6740,Z2351,Z2351⟩,⟨(R u63 Z3265 63),Z7578,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5367 u32 32) u86 86) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1507,(R Z6185 u82 82),Z1507,Z1507⟩,⟨(R u113 Z2570 113),(R Z6914 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3517,Z7807,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5714 u32 32) u96 96) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1857 104),Z6439,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2956 113),Z7110,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4913,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1181,Z5960,Z1181,Z1181⟩,⟨(R u106 Z2172 106),Z6599,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3151 127),(R Z7264 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,(R (R Z5138 u32 32) u96 96),Z512,Z512⟩,⟨Z1371,(R Z6088 u110 110),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6783,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R Z7639 u110 110),Z3325,Z3325⟩⟩,⟨⟨Z685,(R Z5393 u86 86),Z685,Z685⟩,⟨(R Z1549 u96 96),(R Z6212 u82 82),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2634 113),Z6965,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z719 u110 110),(R (R Z5532 u32 32) u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1733 u42 42),Z6260,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7003,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u1 Z206 1),Z3848,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z952 84),(R Z5753 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1922 u102 102),Z6490,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3013,(R Z7167 u110 110),Z3013,Z3013⟩⟩,⟨⟨(R u104 Z394 104),Z4978,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1287,Z6000,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6672,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u118 Z3218 118),Z7422,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z573,Z5185,Z573,Z573⟩,⟨(R u84 Z1428 84),Z6127,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2517 49),Z6847,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3413,Z7686,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z743 79),Z5577,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,Z6312,Z1789,Z1789⟩,⟨(R u63 Z2811 63),(R Z7041 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z256,Z3883,Z256,Z256⟩,⟨Z1046,Z5824,Z1046,Z1046⟩,⟨(R u104 Z2007 104),Z6536,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3080,(R Z7215 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z440 65),(R Z5024 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1303,(R Z6035 u82 82),Z1303,Z1303⟩,⟨Z2303,Z6722,Z2303,Z2303⟩,⟨(R u127 Z3252 127),Z7452,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z5336 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1490,(R Z6156 u110 110),Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z6895,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R Z7729 u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u15 Z760 15),(R (R Z5655 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6410,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2921 49),(R Z7078 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z4788 u32 32) u86 86) u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5914,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R Z2104 u42 42),Z6570,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3112,(R Z7240 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z486,Z5105,Z486,Z486⟩,⟨(R Z1335 u82 82),Z6066,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2362,(R Z6751 u82 82),Z2362,Z2362⟩,⟨(R u63 Z3270 63),Z7588,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5371 u32 32) u86 86) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1517,(R Z6192 u82 82),Z1517,Z1517⟩,⟨Z2594,Z6921,Z2594,Z2594⟩,⟨Z3528,(R Z7839 u110 110),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3793,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5720 u32 32) u96 96) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6447,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2978,Z7118,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),Z4919,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1236,Z5968,Z1236,Z1236⟩,⟨(R u106 Z2182 106),(R Z6614 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3162 127),(R Z7271 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5144 u32 32) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1382,Z6098,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6792,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,Z7644,Z3351,Z3351⟩⟩,⟨⟨Z690,(R Z5411 u86 86),Z690,Z690⟩,⟨Z1553,(R Z6222 u82 82),Z1553,Z1553⟩,⟨Z2655,Z6973,Z2655,Z2655⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z695,(R (R (R Z5455 u32 32) u96 96) u102 102),Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6232 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2688 84),Z6981,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u84 Z173 84),Z3823,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z888 u20 20),(R (R Z5727 u32 32) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1885,Z6455,Z1885,Z1885⟩,⟨(R Z2991 u42 42),Z7125,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4947 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1259,Z5982,Z1259,Z1259⟩,⟨(R Z2210 u44 44),Z6626,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3177,(R Z7291 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z543 79),Z5152,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1390,(R Z6104 u82 82),Z1390,Z1390⟩,⟨(R (R Z2476 u40 40) u44 44),Z6820,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3372,Z7654,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z726 15),(R (R Z5538 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 Z1753 106),(R Z6280 u110 110),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2743 113),Z7013,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1004 84),Z5774,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1942,Z6500,Z1942,Z1942⟩,⟨(R u127 Z3045 127),(R Z7176 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,(R (R (R Z5003 u32 32) u96 96) u102 102),Z406,Z406⟩,⟨Z1292,(R Z6016 u110 110),Z1292,Z1292⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6699 u110 110),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3234 63),Z7428,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z5315 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1447,Z6134,Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R Z6859 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3433,Z7694,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z748 79),(R (R Z5602 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,(R Z6334 u110 110),Z1810,Z1810⟩,⟨(R u127 Z2846 127),(R Z7047 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z267,Z4119,Z267,Z267⟩,⟨(R Z1071 u86 86),Z5856,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2063 104),Z6547,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z3096 u44 44),(R Z7224 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z5049,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1308,Z6043,Z1308,Z1308⟩,⟨Z2339,Z6730,Z2339,Z2339⟩,⟨(R u127 Z3257 127),Z7465,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z5350 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1495,Z6168,Z1495,Z1495⟩,⟨(R u49 Z2544 49),(R Z6904 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,(R Z7765 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z785 79),(R (R Z5662 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6418,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u113 Z2940 113),Z7098,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4857 u32 32) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1153 u24 24),(R Z5938 u110 110),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2116 106),(R Z6586 u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u108 Z3117 108),(R Z7249 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u106 Z498 106),Z5114,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1341,Z6072,Z1341,Z1341⟩,⟨(R Z2370 u42 42),(R Z6756 u82 82),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3317,Z7611,Z3317,Z3317⟩⟩,⟨⟨Z677,(R Z5380 u86 86),Z677,Z677⟩,⟨(R Z1523 u32 32),(R Z6199 u82 82),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u49 Z2610 49),Z6936,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z703,(R (R (R Z5461 u32 32) u96 96) u120 120),Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6246,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2712 49),(R Z6988 u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3829,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z935,(R (R Z5741 u32 32) u96 96),Z935,Z935⟩,⟨Z1894,Z6470,Z1894,Z1894⟩,⟨(R u106 Z3003 106),(R Z7141 u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u88 Z382 88),Z4967,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1273,Z5990,Z1273,Z1273⟩,⟨(R u108 Z2218 108),(R Z6659 u110 110),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3196,Z7331,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),(R Z5161 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1397,Z6111,Z1397,Z1397⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6830,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3380,Z7661,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z732 15),(R Z5542 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1770,Z6292,Z1770,Z1770⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),Z7026,(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5783 u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1977,(R Z6518 u110 110),Z1977,Z1977⟩,⟨(R u127 Z3057 127),(R Z7189 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5008 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1296,Z6026,Z1296,Z1296⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6708,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3241 63),Z7434,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z5327 u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1470,Z6139,Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R Z6880 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3439,Z7706,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3721,Z88,Z88⟩,⟨(R u79 Z752 79),(R (R Z5606 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1815,Z6340,Z1815,Z1815⟩,⟨(R (R Z2880 u40 40) u54 54),Z7057,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z272,(R Z4263 u86 86),Z272,Z272⟩,⟨Z1081,Z5875,Z1081,Z1081⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6556 u110 110),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u108 Z3105 108),(R Z7229 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z471,(R Z5078 u86 86),Z471,Z471⟩,⟨Z1320,Z6055,Z1320,Z1320⟩,⟨(R Z2345 u110 110),Z6736,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3261 127),(R Z7485 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5363 u32 32) u86 86) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,(R Z6176 u82 82),Z1500,Z1500⟩,⟨(R u49 Z2551 49),(R Z6909 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,(R Z7793 u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u79 Z793 79),(R (R Z5709 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 Z1853 108),(R Z6434 u110 110),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2952 113),Z7107,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4907,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 Z1159 88),Z5955,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6591,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3128 63),(R Z7259 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z5124 u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1366,(R Z6085 u110 110),Z1366,Z1366⟩,⟨Z2401,Z6778,Z2401,Z2401⟩,⟨Z3321,Z7631,Z3321,Z3321⟩⟩,⟨⟨Z682,(R (R Z5386 u86 86) u102 102),Z682,Z682⟩,⟨Z1545,(R Z6204 u82 82),Z1545,Z1545⟩,⟨(R u113 Z2624 113),Z6943,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z711,Z5509,Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6254,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6995,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3842,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u84 Z948 84),(R (R Z5749 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1918 u102 102),(R Z6480 u110 110),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u106 Z3008 106),Z7149,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u88 Z391 88),Z4975,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1283,Z5996,Z1283,Z1283⟩,⟨(R u108 Z2225 108),Z6664,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u118 Z3208 118),(R Z7358 u110 110),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z565,Z5178,Z565,Z565⟩,⟨(R u84 Z1422 84),Z6122,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2514 49),Z6836,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,Z7677,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z739 15),(R Z5555 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1786,Z6304,Z1786,Z1786⟩,⟨(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R Z7037 u82 82),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨Z1025,(R Z5807 u102 102),Z1025,Z1025⟩,⟨(R Z2002 u40 40),Z6530,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3071,(R (R Z7198 u82 82) u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z5015,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1300,Z6031,Z1300,Z1300⟩,⟨Z2295,Z6719,Z2295,Z2295⟩,⟨(R u127 Z3249 127),Z7444,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z5332 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1480,(R Z6153 u110 110),Z1480,Z1480⟩,⟨(R u113 Z2533 113),Z6889,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,(R Z7719 u110 110),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z757 79),Z5643,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1822,Z6402,Z1822,Z1822⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z7070,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4740 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5887 u82 82),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z6566,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R u108 Z3109 108),(R Z7235 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z5091 u32 32) u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1327,Z6062,Z1327,Z1327⟩,⟨Z2352,(R Z6744 u110 110),Z2352,Z2352⟩,⟨(R u63 Z3266 63),Z7580,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5368 u32 32) u86 86) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1508,(R Z6186 u82 82),Z1508,Z1508⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6916 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3519,(R Z7812 u110 110),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z146,Z3765,Z146,Z146⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5715 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z1858 108),Z6440,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2958 113),(R Z7114 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4916,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5962 u82 82),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6600,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3152 127),(R Z7266 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1376,Z6090,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6784,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,Z7640,Z3326,Z3326⟩⟩,⟨⟨Z686,(R Z5395 u86 86),Z686,Z686⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z6218 u82 82) u110 110),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2635 113),Z6970,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z720 u110 110),(R (R (R Z5533 u32 32) u96 96) u102 102),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1734 u42 42),Z6264,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7005 u110 110),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z207 1),Z3849,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z969,(R Z5756 u102 102),Z969,Z969⟩,⟨Z1923,Z6491,Z1923,Z1923⟩,⟨Z3018,(R Z7169 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4980 u32 32) u96 96),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1288,Z6006,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6690 u110 110),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u118 Z3221 118),Z7423,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z576,(R Z5187 u120 120),Z576,Z576⟩,⟨(R u84 Z1429 84),Z6128,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2518 49),Z6848,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,Z7688,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z744 79),Z5580,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,Z6314,Z1791,Z1791⟩,⟨(R u63 Z2814 63),(R Z7042 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z257,Z3884,Z257,Z257⟩,⟨Z1048,Z5828,Z1048,Z1048⟩,⟨(R u104 Z2009 104),Z6538,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3082,(R Z7216 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z441 65),(R Z5028 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,(R Z6036 u82 82),Z1304,Z1304⟩,⟨Z2304,Z6723,Z2304,Z2304⟩,⟨(R u127 Z3253 127),Z7453,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z5337 u86 86) u120 120),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1491,Z6158,Z1491,Z1491⟩,⟨(R u113 Z2538 113),(R Z6897 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,Z7731,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3742,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u15 Z762 15),(R (R Z5657 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1845 104),Z6411,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2926 49),Z7081,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4789 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1129,Z5915,Z1129,Z1129⟩,⟨(R Z2105 u42 42),Z6572,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u108 Z3113 108),(R (R Z7244 u82 82) u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u106 Z489 106),(R Z5106 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1336 u82 82),Z6067,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2363,(R Z6752 u82 82),Z2363,Z2363⟩,⟨(R u63 Z3272 63),(R Z7593 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5372 u32 32) u86 86) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1518,(R Z6194 u82 82),Z1518,Z1518⟩,⟨(R u49 Z2595 49),Z6922,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3530,(R Z7850 u110 110),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3794,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5721 u32 32) u96 96) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1863 104),Z6448,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2986 u42 42),Z7119,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),Z4920,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1241,Z5970,Z1241,Z1241⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6615 u110 110),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3163 127),(R (R Z7279 u82 82) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1383,Z6099,Z1383,Z1383⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6814 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,Z7646,Z3352,Z3352⟩⟩,⟨⟨Z691,(R (R Z5420 u32 32) u96 96),Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6223 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2664,Z6974,Z2664,Z2664⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z696,(R (R Z5456 u32 32) u96 96),Z696,Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6236,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u84 Z2693 84),Z6982,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u84 Z177 84),Z3826,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z889,(R (R Z5728 u32 32) u96 96),Z889,Z889⟩,⟨Z1886,Z6456,Z1886,Z1886⟩,⟨Z2992,Z7127,Z2992,Z2992⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4948 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1260,Z5984,Z1260,Z1260⟩,⟨(R Z2212 u44 44),Z6627,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3183,Z7296,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z544 79),(R Z5157 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1392,Z6106,Z1392,Z1392⟩,⟨(R Z2477 u44 44),Z6826,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3375,(R Z7656 u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z728 15),(R (R (R Z5539 u32 32) u96 96) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1758 106),Z6282,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2744 113),Z7015,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1006 84),Z5775,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1947 u40 40) u54 54),Z6504,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u127 Z3049 127),(R Z7177 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5004 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1293,Z6018,Z1293,Z1293⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6700 u110 110),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3235 63),(R Z7430 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5316 u32 32) u86 86) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1452,Z6135,Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z6860,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3434,Z7696,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z749 79),(R (R Z5603 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1812,(R Z6336 u110 110),Z1812,Z1812⟩,⟨(R u127 Z2849 127),(R (R Z7049 u82 82) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z268,Z4169,Z268,Z268⟩,⟨(R Z1072 u86 86),(R Z5863 u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2065 104),Z6548,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3099,(R Z7226 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z452 65),Z5050,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1315,Z6050,Z1315,Z1315⟩,⟨Z2341,(R Z6731 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3258 127),Z7467,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5352 u32 32) u86 86) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,(R Z6170 u82 82),Z1496,Z1496⟩,⟨(R u49 Z2545 49),(R Z6905 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,Z7767,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z786 79),Z5683,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1850 104),Z6420,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2943 113),(R Z7103 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4859 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1154 u24 24),Z5942,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R Z6587 u110 110),Z2135,Z2135⟩,⟨Z3119,(R (R Z7253 u82 82) u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u106 Z500 106),Z5115,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1343,Z6078,Z1343,Z1343⟩,⟨(R Z2371 u42 42),(R (R Z6760 u82 82) u110 110),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3318,Z7622,Z3318,Z3318⟩⟩,⟨⟨Z678,(R (R Z5382 u86 86) u102 102),Z678,Z678⟩,⟨Z1532,(R Z6200 u82 82),Z1532,Z1532⟩,⟨(R u113 Z2621 113),Z6937,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z705,(R (R Z5462 u32 32) u96 96),Z705,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6248,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2713 49),Z6989,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3830,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z939 u20 20),(R (R Z5743 u32 32) u96 96),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1896,Z6472,Z1896,Z1896⟩,⟨Z3004,Z7144,Z3004,Z3004⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4968 u32 32) u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1274,Z5991,Z1274,Z1274⟩,⟨(R u108 Z2219 108),(R Z6660 u110 110),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3201 u54 54),Z7343,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5163 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1398,Z6112,Z1398,Z1398⟩,⟨(R u49 Z2509 49),Z6831,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3392,(R Z7663 u110 110),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z734 15),Z5547,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1782,Z6298,Z1782,Z1782⟩,⟨(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),(R Z7031 u110 110),(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1016 84),(R Z5791 u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1989,(R Z6520 u110 110),Z1989,Z1989⟩,⟨(R u127 Z3062 127),(R Z7190 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z5009 u32 32) u96 96) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1297,Z6027,Z1297,Z1297⟩,⟨(R u108 Z2285 108),Z6713,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3244 63),(R Z7440 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u108 Z600 108),(R Z5328 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1471,Z6140,Z1471,Z1471⟩,⟨(R u113 Z2529 113),Z6882,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R Z7708 u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z753 79),Z5611,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,Z6346,Z1817,Z1817⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z7064 u110 110),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z275,(R Z4267 u86 86),Z275,Z275⟩,⟨Z1082,Z5879,Z1082,Z1082⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z6558,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨Z3106,(R Z7230 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z480,(R Z5083 u86 86),Z480,Z480⟩,⟨Z1321,Z6056,Z1321,Z1321⟩,⟨Z2347,Z6737,Z2347,Z2347⟩,⟨(R u127 Z3263 127),Z7567,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z5364 u32 32) u86 86) u96 96) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1505,(R Z6182 u82 82),Z1505,Z1505⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6911 u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3505,Z7795,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z810 u96 96),(R (R Z5712 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6436 u110 110),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u113 Z2953 113),Z7108,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4909,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 Z1162 88),Z5956,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2170 106),Z6592,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3138 63),(R (R Z7261 u82 82) u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u106 Z505 106),Z5125,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1369,(R Z6086 u110 110),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6781,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3323,Z7633,Z3323,Z3323⟩⟩,⟨⟨Z683,(R (R (R Z5387 u86 86) u102 102) u120 120),Z683,Z683⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6210 u82 82),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2632 113),Z6959,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z714,(R (R Z5510 u32 32) u96 96),Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6256,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2724 u54 54),Z6998,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z949 84),(R (R (R Z5750 u32 32) u96 96) u120 120),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1919 u102 102),Z6482,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3009,Z7151,Z3009,Z3009⟩⟩,⟨⟨(R u104 Z392 104),(R Z4976 u120 120),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1285,Z5998,Z1285,Z1285⟩,⟨Z2241,Z6670,Z2241,Z2241⟩,⟨(R u118 Z3212 118),(R Z7366 u110 110),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z567,Z5183,Z567,Z567⟩,⟨Z1423,Z6125,Z1423,Z1423⟩,⟨(R u49 Z2515 49),Z6838,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3399,(R Z7682 u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z741 15),Z5561,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1787,Z6306,Z1787,Z1787⟩,⟨Z2806,(R Z7038 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1038,(R Z5809 u102 102),Z1038,Z1038⟩,⟨(R u104 Z2004 104),Z6534,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3073,(R Z7199 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),Z5017,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1301,Z6032,Z1301,Z1301⟩,⟨Z2300,Z6720,Z2300,Z2300⟩,⟨(R u127 Z3250 127),Z7445,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z605,(R Z5334 u86 86),Z605,Z605⟩,⟨Z1481,(R Z6154 u110 110),Z1481,Z1481⟩,⟨(R u113 Z2534 113),Z6890,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,Z7720,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z758,(R (R Z5653 u32 32) u96 96),Z758,Z758⟩,⟨Z1828,Z6406,Z1828,Z1828⟩,⟨Z2912,Z7071,Z2912,Z2912⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4755,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1099 u24 24) u54 54),Z5890,(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z2083,Z6567,Z2083,Z2083⟩,⟨Z3110,(R Z7237 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R Z484 u42 42),Z5094,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1330,Z6063,Z1330,Z1330⟩,⟨Z2357,Z6747,Z2357,Z2357⟩,⟨(R u63 Z3267 63),(R Z7584 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5369 u32 32) u86 86) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1509,(R Z6188 u82 82),Z1509,Z1509⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6917,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3521,Z7816,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z150,Z3773,Z150,Z150⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5717 u32 32) u96 96) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z1859 108),Z6445,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2965,Z7115,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z4917,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R Z5964 u82 82),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6607,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3153 127),(R (R Z7268 u82 82) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5140 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1377,Z6091,Z1377,Z1377⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6785,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,Z7642,Z3327,Z3327⟩⟩,⟨⟨Z688,(R Z5406 u86 86),Z688,Z688⟩,⟨(R Z1551 u86 86),(R (R Z6219 u82 82) u110 110),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2636 113),Z6971,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z721 u110 110),(R (R Z5534 u32 32) u96 96),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1735,Z6270,Z1735,Z1735⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7006,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z212 1),Z3854,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5757 u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1929,Z6494,Z1929,Z1929⟩,⟨(R u63 Z3024 63),Z7171,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z397 104),Z4981,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1289,Z6008,Z1289,Z1289⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6691 u110 110),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R Z3226 u110 110),Z7424,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z577,Z5188,Z577,Z577⟩,⟨(R u84 Z1434 84),Z6130,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2520 49),(R Z6852 u110 110),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3418,Z7689,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3699,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z745 79),(R (R Z5598 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1796,Z6316,Z1796,Z1796⟩,⟨(R u63 Z2815 63),(R Z7043 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,Z3885,Z261,Z261⟩,⟨Z1049,Z5830,Z1049,Z1049⟩,⟨(R u104 Z2010 104),Z6539,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3086,(R Z7217 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),Z5031,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1305,Z6038,Z1305,Z1305⟩,⟨Z2314,Z6725,Z2314,Z2314⟩,⟨(R u127 Z3254 127),Z7458,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z5340 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1492,Z6159,Z1492,Z1492⟩,⟨(R u113 Z2540 113),Z6898,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,Z7740,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3745,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u15 Z763 15),(R (R Z5659 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z1846 108),Z6412,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2929 49),Z7095,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4790 u86 86) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1141,Z5918,Z1141,Z1141⟩,⟨(R Z2107 u42 42),Z6578,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u108 Z3114 108),(R Z7245 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u106 Z492 106),Z5109,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1338 u82 82),Z6068,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2364,(R Z6753 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3291 127),Z7596,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z669,(R (R Z5373 u86 86) u102 102),Z669,Z669⟩,⟨Z1519,(R Z6195 u82 82),Z1519,Z1519⟩,⟨(R u49 Z2596 49),(R Z6928 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3533⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3799,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z885 u20 20),(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1871,Z6450,Z1871,Z1871⟩,⟨(R Z2988 u42 42),Z7120,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z353,(R Z4938 u86 86),Z353,Z353⟩,⟨Z1247,Z5972,Z1247,Z1247⟩,⟨Z2189,(R Z6616 u110 110),Z2189,Z2189⟩,⟨(R u127 Z3164 127),(R Z7280 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z5146 u32 32) u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1387,Z6100,Z1387,Z1387⟩,⟨Z2454,Z6817,Z2454,Z2454⟩,⟨Z3353,(R Z7648 u110 110),Z3353,Z3353⟩⟩,⟨⟨Z692,(R (R Z5432 u32 32) u96 96),Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6224 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2670 u20 20),Z6976,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z697,(R (R Z5458 u32 32) u96 96),Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6242,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2694 u120 120),Z6984,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u84 Z179 84),Z3827,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z917,(R (R Z5730 u32 32) u96 96),Z917,Z917⟩,⟨Z1891,Z6458,Z1891,Z1891⟩,⟨Z2995,Z7136,Z2995,Z2995⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4951 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1262,Z5986,Z1262,Z1262⟩,⟨(R Z2214 u44 44),Z6628,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3184,Z7297,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z550 79),(R Z5159 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1393,Z6108,Z1393,Z1393⟩,⟨(R (R Z2479 u40 40) u44 44),Z6828,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3376,Z7657,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨(R u15 Z730 15),(R (R Z5540 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1761 u102 102),Z6284,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2745 113),(R Z7023 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5779,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R Z1948 u40 40) u54 54),Z6510,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u127 Z3050 127),(R Z7178 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5006 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1294,Z6020,Z1294,Z1294⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6706,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3238 63),Z7431,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z5323 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1456,Z6136,Z1456,Z1456⟩,⟨(R u113 Z2526 113),Z6862,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3436,(R Z7701 u110 110),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z750 79),(R (R Z5604 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1813,Z6338,Z1813,Z1813⟩,⟨(R u127 Z2852 127),(R Z7050 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z269,(R Z4257 u86 86),Z269,Z269⟩,⟨(R Z1074 u86 86),Z5864,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2074 104),(R Z6554 u110 110),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u108 Z3100 108),(R Z7227 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z459,Z5053,Z459,Z459⟩,⟨Z1317,Z6052,Z1317,Z1317⟩,⟨(R Z2342 u110 110),Z6733,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3259 127),(R Z7475 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5359 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,(R Z6172 u82 82),Z1497,Z1497⟩,⟨(R u49 Z2549 49),(R Z6906 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,(R Z7783 u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u79 Z788 79),(R Z5699 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z1851 104),Z6426,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2946 113),Z7104,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4894,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 Z1156 88),Z5943,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6588 u110 110),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3126 63),(R Z7254 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z5116 u32 32) u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1356,Z6079,Z1356,Z1356⟩,⟨(R Z2373 u42 42),(R Z6761 u82 82),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3319,(R Z7627 u110 110),Z3319,Z3319⟩⟩,⟨⟨Z679,(R (R Z5384 u86 86) u102 102),Z679,Z679⟩,⟨Z1533,(R Z6202 u82 82),Z1533,Z1533⟩,⟨(R u113 Z2622 113),Z6938,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z708,(R (R Z5463 u32 32) u96 96),Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6250,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2717 49),Z6991,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z189,Z3831,Z189,Z189⟩,⟨(R Z940 u20 20),(R (R (R Z5747 u32 32) u96 96) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R Z6478 u110 110),Z1897,Z1897⟩,⟨Z3006,Z7146,Z3006,Z3006⟩⟩,⟨⟨(R u88 Z385 88),Z4971,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1280,Z5992,Z1280,Z1280⟩,⟨(R u108 Z2223 108),Z6662,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3202 u54 54),(R Z7349 u110 110),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z557 79),Z5166,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,Z6118,Z1404,Z1404⟩,⟨(R u49 Z2510 49),Z6833,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3393,Z7666,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z735 15),(R Z5548 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1783,Z6301,Z1783,Z1783⟩,⟨(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R Z7033 u110 110),(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5802 u102 102),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1990,Z6522,Z1990,Z1990⟩,⟨(R u127 Z3063 127),(R Z7192 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5010 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1298,Z6028,Z1298,Z1298⟩,⟨(R u108 Z2288 108),(R Z6714 u82 82),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3247 63),Z7441,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z601 108),(R (R (R Z5329 u32 32) u86 86) u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1478,Z6146,Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R Z6884 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,Z7709,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z754 79),(R Z5623 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1818,Z6347,Z1818,Z1818⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z7067,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z284,(R (R (R Z4271 u32 32) u86 86) u96 96),Z284,Z284⟩,⟨Z1084,Z5882,Z1084,Z1084⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z6559,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u108 Z3107 108),(R Z7232 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z481 u42 42),(R Z5084 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1324,Z6058,Z1324,Z1324⟩,⟨Z2350,Z6739,Z2350,Z2350⟩,⟨Z3264,Z7577,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5365 u32 32) u86 86) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1506,(R Z6184 u82 82),Z1506,Z1506⟩,⟨(R u113 Z2569 113),(R (R Z6913 u82 82) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3506,Z7805,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5713 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1856 104),Z6438,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2955 113),Z7109,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4910 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1168,Z5958,Z1168,Z1168⟩,⟨(R u106 Z2171 106),Z6598,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3140 63),(R Z7262 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z506,(R (R Z5127 u32 32) u96 96),Z506,Z506⟩,⟨Z1370,(R Z6087 u110 110),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6782,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,Z7634,Z3324,Z3324⟩⟩,⟨⟨Z684,(R (R Z5388 u86 86) u102 102),Z684,Z684⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6211 u82 82),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2633 113),Z6960,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z718,(R (R Z5521 u32 32) u96 96),Z718,Z718⟩,⟨Z1712,Z6258,Z1712,Z1712⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7000,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z951 84),(R (R (R Z5751 u32 32) u96 96) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1920 u102 102),Z6484,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u106 Z3010 106),(R Z7159 u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u88 Z393 88),Z4977,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1286,Z5999,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6671,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u118 Z3214 118),Z7411,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z568,(R Z5184 u120 120),Z568,Z568⟩,⟨Z1424,Z6126,Z1424,Z1424⟩,⟨(R u49 Z2516 49),Z6840,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3412,(R Z7684 u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z742 79),Z5565,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,Z6310,Z1788,Z1788⟩,⟨(R u63 Z2808 63),(R Z7040 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z251,Z3882,Z251,Z251⟩,⟨Z1044,(R Z5812 u102 102),Z1044,Z1044⟩,⟨(R u104 Z2006 104),Z6535,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3075,(R Z7201 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z437 65),(R Z5018 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1302,(R Z6034 u82 82),Z1302,Z1302⟩,⟨Z2302,Z6721,Z2302,Z2302⟩,⟨(R u127 Z3251 127),Z7450,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z5335 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1482,(R Z6155 u110 110),Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z6891,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,(R Z7727 u110 110),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u15 Z759 15),(R (R (R Z5654 u32 32) u96 96) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1834,Z6408,Z1834,Z1834⟩,⟨(R u49 Z2920 49),Z7074,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4758,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5891,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2096,Z6568,Z2096,Z2096⟩,⟨(R u108 Z3111 108),(R Z7238 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z5104 u32 32) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1333,Z6064,Z1333,Z1333⟩,⟨Z2358,(R Z6749 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3269 63),Z7587,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z5370 u32 32) u86 86) u96 96) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R Z6190 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2575 113),Z6920,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,(R Z7837 u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z159,Z3774,Z159,Z159⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5719 u32 32) u96 96) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6446,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2969,Z7117,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z343 79),(R Z4918 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,Z5966,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6608,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3154 127),(R Z7269 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5143 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1381,Z6092,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6790,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,Z7643,Z3328,Z3328⟩⟩,⟨⟨Z689,(R Z5408 u86 86),Z689,Z689⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z6220 u82 82) u110 110),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2647,Z6972,Z2647,Z2647⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z722 u110 110),(R (R Z5536 u32 32) u96 96),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1736 u42 42),Z6272,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2738 113),Z7010,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3858,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5758 u102 102) u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1931,Z6496,Z1931,Z1931⟩,⟨(R u63 Z3025 63),(R Z7173 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4991 u32 32) u96 96),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1290,(R Z6014 u110 110),Z1290,Z1290⟩,⟨(R u108 Z2273 108),(R Z6692 u110 110),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3232 63),Z7425,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z579,(R Z5313 u86 86),Z579,Z579⟩,⟨(R u84 Z1435 84),Z6131,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2521 49),Z6855,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3420,Z7691,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z746 79),(R (R (R Z5599 u32 32) u96 96) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1798,Z6318,Z1798,Z1798⟩,⟨(R u63 Z2820 63),(R Z7044 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z262,Z3886,Z262,Z262⟩,⟨Z1063,Z5853,Z1063,Z1063⟩,⟨Z2029,Z6540,Z2029,Z2029⟩,⟨Z3089,(R Z7218 u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z447 65),Z5035,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1306,Z6040,Z1306,Z1306⟩,⟨Z2318,(R Z6727 u110 110),Z2318,Z2318⟩,⟨(R u127 Z3255 127),Z7462,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z612,(R (R (R Z5341 u32 32) u86 86) u96 96),Z612,Z612⟩,⟨Z1493,Z6160,Z1493,Z1493⟩,⟨Z2541,Z6900,Z2541,Z2541⟩,⟨Z3489,Z7745,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u15 Z765 15),(R (R (R Z5660 u32 32) u96 96) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1847,Z6414,Z1847,Z1847⟩,⟨(R u49 Z2930 49),Z7096,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4815 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1142,Z5922,Z1142,Z1142⟩,⟨(R Z2108 u42 42),Z6579,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3115,(R Z7247 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u106 Z495 106),Z5110,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1339 u82 82),Z6070,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2368,(R Z6754 u82 82),Z2368,Z2368⟩,⟨(R u127 Z3293 127),(R Z7601 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z671,(R Z5377 u86 86),Z671,Z671⟩,⟨Z1520,(R Z6196 u82 82),Z1520,Z1520⟩,⟨(R u49 Z2597 49),Z6931,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3536⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3800,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z886 u20 20),(R (R (R Z5723 u32 32) u96 96) u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1873,Z6452,Z1873,Z1873⟩,⟨(R Z2989 u42 42),Z7122,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z354,(R (R (R Z4941 u32 32) u86 86) u96 96),Z354,Z354⟩,⟨Z1256,Z5978,Z1256,Z1256⟩,⟨Z2203,Z6619,Z2203,Z2203⟩,⟨(R u127 Z3165 127),(R (R Z7287 u82 82) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5147 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1388,(R Z6102 u82 82),Z1388,Z1388⟩,⟨Z2470,Z6818,Z2470,Z2470⟩,⟨Z3357,Z7649,Z3357,Z3357⟩⟩,⟨⟨Z693,(R (R Z5443 u32 32) u96 96),Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2671 u20 20),(R Z6978 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28004 ok28004)
