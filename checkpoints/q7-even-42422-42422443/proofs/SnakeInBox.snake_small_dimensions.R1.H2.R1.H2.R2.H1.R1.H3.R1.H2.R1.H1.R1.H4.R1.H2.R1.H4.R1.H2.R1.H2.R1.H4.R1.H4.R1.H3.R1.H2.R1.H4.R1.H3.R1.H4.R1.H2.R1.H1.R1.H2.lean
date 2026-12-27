import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s38761 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260709) (lf 1044936277747367944) (lf 90117)) (node (lf 1826977) (lf 900827139535339566) (lf 990899682509815876) (lf 1826977)) (node (lf 127008023109831) (lf 9298140881439586730008) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899593) (lf 122604673597448) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 40133852274697) (lf 3162451) (lf 134152767569932) (lf 40133852274697)) (node (lf 57727112224777) (lf 963875884313002048) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717255) (lf 864793387331960872) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 1044940126843371540) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170760) (lf 3506559) (lf 9003001981259928535060) (lf 87970662170760)) (node (lf 12148170901) (lf 918820095554453520) (lf 12148170901) (lf 12148170901)) (node (lf 2040023) (lf 8855337974269622157364) (lf 2040023) (lf 2040023)) (node (lf 16712114409) (lf 134155384815658) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330320810210796666888) (lf 1080947480969371672) (lf 7748434242956652068902) (lf 10330320810210796666888)) (node (lf 16980123829) (lf 8043708236831480463376) (lf 16980123829) (lf 16980123829)) (node (lf 1876163) (lf 9298239982621621616704) (lf 1876163) (lf 1876163)) (node (lf 1056893) (lf 1099005867393450088) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1335431) (lf 3440943) (lf 8117513223126915891208) (lf 1335431)) (node (lf 4362346521) (lf 878304193998700596) (lf 134152767570028) (lf 4362346521)) (node (lf 4899512329) (lf 8043591149838238384156) (lf 4899512329) (lf 4899512329)) (node (lf 7181262891) (lf 1044940126038065160) (lf 7181262891) (lf 7181262891))) (node (node (lf 900803497552822404) (lf 3408225) (lf 101165002162196) (lf 900803497552822404)) (node (lf 11142328850567594852366) (lf 1080973872671359048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 925713) (lf 1080973869248479272) (lf 925713) (lf 925713)) (node (lf 13724918087124272316468) (lf 122608834625572) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161207443) (lf 107212047712272) (lf 111055640805412) (lf 14161207443)) (node (lf 101717107957927) (lf 1134986279256391696) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694859) (lf 7379535399074901999670) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 122609103994954) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805780617) (lf 878304192388087836) (lf 9002920926362240368678) (lf 10805780617)) (node (lf 1564847) (lf 7600761203478323494936) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 9298122893429356281928) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 6124985639985762959368) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 1098959680723648524) (lf 2483200005)) (node (lf 417827) (lf 837769597188259894) (lf 1044950569519480914) (lf 417827)) (node (lf 58829979639883) (lf 9150485866255372320796) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 14966784012) (lf 7449960495) (lf 7449960495))) (node (node (lf 15944059559941) (lf 3260781) (lf 747678909252026388) (lf 15944059559941)) (node (lf 131954281660560) (lf 1117005970372755534) (lf 131954281660560) (lf 131954281660560)) (node (lf 1810643) (lf 1135043453861691432) (lf 1810643) (lf 1810643)) (node (lf 8121147507) (lf 1004400584578973734) (lf 8121147507) (lf 8121147507))) (node (node (lf 99516071190675) (lf 981891930814890000) (lf 120958627840036) (lf 99516071190675)) (node (lf 106115288719513) (lf 8855247882485865283600) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369947) (lf 918839889582620730) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227619420) (lf 1004423676336767044) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698111123) (lf 95668450738216) (lf 120958627840042) (lf 14698111123)) (node (lf 1630403) (lf 8043591147639215128600) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1080983771027472474) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 882780298319003656) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 990883183660941324) (lf 9597689991)) (node (lf 30239724199943) (lf 864793393975787578) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634004080183119200394) (lf 9298239962830412316700) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 70926084186217) (lf 122605478903828) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745222795) (lf 3449251) (lf 990893083024130068) (lf 11745222795)) (node (lf 6863008549520194945170) (lf 6641512492847125954576) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832672917) (lf 1080976072432812078) (lf 14832672917) (lf 14832672917)) (node (lf 2039929) (lf 1099000915765919782) (lf 2039929) (lf 2039929))) (node (node (lf 5838659591) (lf 878301993096364056) (lf 115455969345572) (lf 5838659591)) (node (lf 11585104751532957843482) (lf 9150449830861283524624) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827023) (lf 9150485886046581620800) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 1044957722653294666) (lf 2105567) (lf 2105567))) (node (node (lf 14832345243) (lf 117660831105064) (lf 882806693980307506) (lf 14832345243)) (node (lf 13758931077) (lf 7896107267041817853976) (lf 13758931077) (lf 13758931077)) (node (lf 66527500755017) (lf 122605479125012) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424537) (lf 101164196904968) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 8117450172732132589576) (lf 155659)) (node (lf 1826971) (lf 963865988708352046) (lf 990900782021443654) (lf 1826971)) (node (lf 7896134315035445444742) (lf 864776894657396764) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080992019110461640) (lf 122604673646600) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 79791760605864921497911300) (lf 3342675) (lf 107759387836428) (lf 79791760605864921497911300)) (node (lf 1333122667058069512) (lf 1080971125838446656) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1071978770998050958) (lf 1135009369000722472) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 1099000914557960212) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 95668450910254) (lf 91262283989028) (lf 3422724115)) (node (lf 16443187381) (lf 8855139796094808195088) (lf 16443187381) (lf 16443187381)) (node (lf 16711868569) (lf 963882482523619380) (lf 16711868569) (lf 16711868569)) (node (lf 141303956185273) (lf 1004411580500721714) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1261025489527668744) (lf 1134990677302861848) (lf 9002812839971183280166) (lf 1261025489527668744)) (node (lf 2072757) (lf 8855401004873196158992) (lf 2072757) (lf 2072757)) (node (lf 1892547) (lf 981896882375311432) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 74769206706184) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597579) (lf 3162419) (lf 990866692060708872) (lf 1597579)) (node (lf 532513) (lf 112163273736244) (lf 9002902928456405270596) (lf 532513)) (node (lf 13490512069) (lf 7600878299267658596380) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930667) (lf 1098953083654234120) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1006739467) (lf 3539297) (lf 990873288056274964) (lf 1006739467)) (node (lf 16040452239) (lf 1135017068199903304) (lf 16040452239) (lf 16040452239)) (node (lf 50033618214931) (lf 117661435084840) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114419) (lf 120959097602084) (lf 16712114419) (lf 16712114419))) (node (node (lf 7748434236364146507923) (lf 878300893047848976) (lf 7248101412) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 7600842263873569800208) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388745191309338) (lf 7600959378354602573878) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846250203) (lf 122610311954524) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 900827138327379996) (lf 9003001991155533185062) (lf 1269787)) (node (lf 1441222253865320480) (lf 9297861658262689251352) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315693605) (lf 9150666034429723279432) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 7231790284410349322248) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 12348325900) (lf 13221568645)) (node (lf 55528894308389) (lf 112162401181750) (lf 9003056064037875679324) (lf 55528894308389)) (node (lf 12175328513094792527882) (lf 981896879422521372) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 122608834625548) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206980094170578948) (lf 3441009) (lf 882786895388819476) (lf 1206980094170578948)) (node (lf 63225878454323) (lf 1080981571400237142) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832787653) (lf 7379535394676855488558) (lf 14832787653) (lf 14832787653)) (node (lf 7986798679) (lf 1004410480183771174) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147957909) (lf 1116999919636250640) (lf 891820483057057828) (lf 12147957909)) (node (lf 136901614280857) (lf 918834389205827600) (lf 136901614280857) (lf 136901614280857)) (node (lf 1567320846287716380) (lf 7600959380553625829434) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249050869) (lf 122608700719172) (lf 17249050869) (lf 17249050869))) (node (node (lf 8043618171440365453450) (lf 102265520603176) (lf 891820483057057834) (lf 8043618171440365453450)) (node (lf 1459221259681833026) (lf 7379517368183718068248) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040927463) (lf 1135039061183922288) (lf 16040927463) (lf 16040927463)) (node (lf 3260685) (lf 990866690986508296) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 12348375052) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 1135009371618508858) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960038027460) (lf 819754091852234792) (lf 120960038027460) (lf 120960038027460)) (node (lf 17248952553) (lf 122605478952980) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892968591) (lf 3219847) (lf 7305793440084505690132) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 918817896531165200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 6863008549512073887796) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 14966784042) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893319) (lf 864774695835664408) (lf 127550597431332) (lf 10268893319)) (node (lf 138001260109979) (lf 7896107262643771342864) (lf 138001260109979) (lf 138001260109979)) (node (lf 843877) (lf 981896881838440512) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 1044957723190165586) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489084564) (lf 131948912074792) (lf 101167016017970) (lf 990879889489084564)) (node (lf 1630279) (lf 9298059816646293913624) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 122608834625599) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 990866690986557448) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 7453376393276635529224) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 1080971124630487086) (lf 1044946176573243466) (lf 1826959)) (node (lf 1646665) (lf 963856087935942684) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 122607895642120) (lf 1925227) (lf 1925227))) (node (node (lf 110511187370119) (lf 3359067) (lf 115455969345548) (lf 110511187370119)) (node (lf 10994736881380117200906) (lf 112163609141320) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7583948873) (lf 981890277923356712) (lf 7583948873) (lf 7583948873)) (node (lf 2007157) (lf 14965620772) (lf 2007157) (lf 2007157))) (node (node (lf 5570256915) (lf 100066497421366) (lf 945847186716147748) (lf 5570256915)) (node (lf 1499191) (lf 819734300642836496) (lf 1499191) (lf 1499191)) (node (lf 16711753881) (lf 1135019268364009524) (lf 16711753881) (lf 16711753881)) (node (lf 2056315) (lf 1044940128856637490) (lf 2056315) (lf 2056315))) (node (node (lf 10268893321) (lf 89620666974236) (lf 1044936279760633894) (lf 10268893321)) (node (lf 1564735) (lf 9298140877041540218896) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 7896134315027861192776) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 882780298318807048) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3326259) (lf 1098953083654602760) (lf 1089541)) (node (lf 10805780625) (lf 963877534721294388) (lf 9003056050843736145988) (lf 10805780625)) (node (lf 13490512009) (lf 7600923335263932383260) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441600868458) (lf 122605478772748) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 2885804043) (lf 3342691) (lf 747678904822841364) (lf 2885804043)) (node (lf 1433745) (lf 117661435977814) (lf 1433745) (lf 1433745)) (node (lf 12470512453668770955282) (lf 138552156323880) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980582645) (lf 7248273444) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944596496389) (lf 878307490117713936) (lf 891810587452260388) (lf 15944596496389)) (node (lf 7010591510958326464662) (lf 9150368766067990708240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 9298059833138968330294) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 14966784108) (lf 2072701) (lf 2072701))) (node (node (lf 3959644171) (lf 963877533110681628) (lf 101167015542826) (lf 3959644171)) (node (lf 2105537) (lf 112160386908184) (lf 2105537) (lf 2105537)) (node (lf 16443580645) (lf 981897982155374670) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 8117233999950018412552) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 120952453365772) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 963877534855512118) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 113813212455051) (lf 7896134290838605381660) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943791) (lf 122610311200780) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239499) (lf 3178869) (lf 828760197903564820) (lf 3154239499)) (node (lf 92487031301390908245950482) (lf 1117012567442522202) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443400341) (lf 918844286823890990) (lf 16443400341) (lf 16443400341)) (node (lf 16712130791) (lf 1004418176765280294) (lf 16712130791) (lf 16712130791))) (node (node (lf 6641530511650192507012) (lf 878287699444989976) (lf 107759387836452) (lf 6641530511650192507012)) (node (lf 9150449853405433594008) (lf 7379535378184181071888) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 139103053766861) (lf 9298059835337991585850) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056887) (lf 1004418178912763974) (lf 1056887) (lf 1056887))) (node (node (lf 18143888187405) (lf 105557613084712) (lf 1098986069003108394) (lf 18143888187405)) (node (lf 1459221259480481796) (lf 7379562404179991855128) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 9298239990318203011150) (lf 16040911047) (lf 16040911047)) (node (lf 3424531) (lf 747672307753074696) (lf 3424531) (lf 3424531)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 1098976173398310924) (lf 13356032135)) (node (lf 819750800901554310) (lf 900825483422752832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120960038027460) (lf 927840484519739432) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679219) (lf 122607895740436) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973581) (lf 3441021) (lf 7748524305053594992660) (lf 1140973581)) (node (lf 64324987412501) (lf 9150269686876188377104) (lf 64324987412501) (lf 64324987412501)) (node (lf 1540278906820018198) (lf 7379562419573154644020) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1693423836756607080) (lf 122608834625578) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 12282159239) (lf 112163273506840) (lf 101166210170918) (lf 12282159239)) (node (lf 12953542813) (lf 9298059812248247402512) (lf 12953542813) (lf 12953542813)) (node (lf 843811) (lf 8855365002464456196160) (lf 843811) (lf 843811)) (node (lf 2023615) (lf 1044956072647655516) (lf 2023615) (lf 2023615))) (node (node (lf 516123) (lf 138546787147816) (lf 882803390747803698) (lf 516123)) (node (lf 47834057990151) (lf 1080976070956417048) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205487820872) (lf 127558314950719) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408159) (lf 828760197098258440) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 9002902895471056437256) (lf 1335429)) (node (lf 2214830097) (lf 1135014320159031342) (lf 120958627971164) (lf 2214830097)) (node (lf 7047028807) (lf 1134992876326158364) (lf 7047028807) (lf 7047028807)) (node (lf 7315742763) (lf 1004418174752014344) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187435657) (lf 3539291) (lf 1099005860212703244) (lf 110511187435657)) (node (lf 61026049810447) (lf 963880284506996808) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583948817) (lf 112163608395816) (lf 7583948817) (lf 7583948817)) (node (lf 68727597867109) (lf 14966784036) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 734170311808974864) (lf 1098969576328445988) (lf 10403094675)) (node (lf 65424633159703) (lf 927820693310341136) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626206978131) (lf 8855419039062914973748) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255266907) (lf 1099000916571226162) (lf 8255266907) (lf 8255266907))) (node (node (lf 101715094446217) (lf 878300893853155356) (lf 882796793678037030) (lf 101715094446217)) (node (lf 516143) (lf 6420169582758764707864) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 9298086864632337252424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018049) (lf 1044909887320064008) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 101165002031116) (lf 4630585349)) (node (lf 1335331) (lf 1116991674574110772) (lf 9003056051943247773766) (lf 1335331)) (node (lf 128106595131529) (lf 7600959364060951412764) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211047) (lf 122606686879756) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 3342697) (lf 7305658332095684329492) (lf 13624270987)) (node (lf 1581201) (lf 136353133650040) (lf 1581201) (lf 1581201)) (node (lf 14698569875) (lf 1080983764853276712) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 134155384815652) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836931263069331474) (lf 927831143100301328) (lf 107764488110116) (lf 10182836931263069331474)) (node (lf 9076653868811560468630) (lf 918833289694183440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 8855364996966898057270) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558125) (lf 909834881834975295) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361547) (lf 1116982328255512604) (lf 107764488110122) (lf 10537361547)) (node (lf 581699) (lf 7379481339386699038744) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 981902380201885782) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 747672307484622856) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 801731996492808204) (lf 4764852231)) (node (lf 25841275035655) (lf 1080971125167358006) (lf 25841275035655) (lf 25841275035655)) (node (lf 120410416439435) (lf 9298122869240100470812) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855513644349823500462) (lf 14966161420) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3342709) (lf 801722104780570644) (lf 5301985295)) (node (lf 133602945179827) (lf 1135039060579942512) (lf 133602945179827) (lf 133602945179827)) (node (lf 2007237) (lf 9150485876150976970798) (lf 2007237) (lf 2007237)) (node (lf 16577781975) (lf 1044957720237375526) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 878297595049787416) (lf 108858899480612) (lf 3691192343)) (node (lf 1531963) (lf 7600923328666862616592) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 7600959383852160712768) (lf 16980353181) (lf 16980353181)) (node (lf 14093889000144529899582) (lf 122608834936902) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10477894764999764770828) (lf 113260637044776) (lf 1044946171204288554) (lf 10477894764999764770828)) (node (lf 15369576645) (lf 8855301930079440338968) (lf 15369576645) (lf 15369576645)) (node (lf 15503777959) (lf 9298239996915272777818) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 8117315064743311228936) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541129293831) (lf 3342667) (lf 115461069619212) (lf 22541129293831)) (node (lf 8486322024707295297670) (lf 112163273834560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 864791188308672552) (lf 7449731143) (lf 7449731143)) (node (lf 8255332403) (lf 1004413777510744084) (lf 8255332403) (lf 8255332403))) (node (node (lf 2214731789) (lf 3383707) (lf 8560235087493820203028) (lf 2214731789)) (node (lf 1387172460461703188) (lf 6641530507245635469328) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16577650887) (lf 9150449850652492824628) (lf 16577650887) (lf 16577650887)) (node (lf 136905775456441) (lf 127558314950698) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253401) (lf 963877532842246168) (lf 1044926379994726438) (lf 1253401)) (node (lf 1532061) (lf 1080976070419546128) (lf 1532061) (lf 1532061)) (node (lf 106994141370981130044981282) (lf 9150548936441364922432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 1099000919389798492) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 878301994572759086) (lf 9003056040948131495986) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 8855364980474223640600) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 860268901815189512) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522847) (lf 891813890416492552) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 101164197445640) (lf 155653)) (node (lf 1269911) (lf 112161864310830) (lf 1044942878038360132) (lf 1269911)) (node (lf 118211393151111) (lf 9150666008041444212760) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803273) (lf 860278797419986952) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 40134926016521) (lf 3227987) (lf 891820483057057804) (lf 40134926016521)) (node (lf 1333088032240467976) (lf 963875879145463872) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 113813078204559) (lf 900822184887795752) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 1044957719029415956) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 3539327) (lf 1044916484659019796) (lf 1204243)) (node (lf 16443154611) (lf 7600761199080276983824) (lf 16443154611) (lf 16443154611)) (node (lf 1761433) (lf 9150485879449511854132) (lf 1761433) (lf 1761433)) (node (lf 136905641238713) (lf 122607895986226) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1261025489527685140) (lf 1080971123154092056) (lf 8117369124431514189862) (lf 1261025489527685140)) (node (lf 1581213) (lf 8855364976076177129488) (lf 1581213) (lf 1581213)) (node (lf 1876131) (lf 9298276011418640646208) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 134153237332076) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597575) (lf 3457327) (lf 945830695786921992) (lf 1597575)) (node (lf 270361) (lf 864790095440904244) (lf 7748524331441874059332) (lf 270361)) (node (lf 57729259970569) (lf 8855247889082935050268) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 1044957718224109576) (lf 16040943819) (lf 16040943819))) (node (node (lf 900803498022609030) (lf 3440993) (lf 882786895388770324) (lf 900803498022609030)) (node (lf 11142328850567594819598) (lf 1080973869248479299) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513271052682723344) (lf 1117002666804314152) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 13724936101522781798452) (lf 122609103093796) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013756563) (lf 783715955024183312) (lf 115454224187428) (lf 12013756563)) (node (lf 101717107957911) (lf 6641611572038928285712) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 7379562420672666271798) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980598971) (lf 115461540216914) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416458905) (lf 864780749122306076) (lf 9002956955159259398182) (lf 12416458905)) (node (lf 1581121) (lf 8043483061248158040088) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 8855419050058031251528) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 666607514460258312) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 91262015537164) (lf 4630683653)) (node (lf 1368227) (lf 864791194952532022) (lf 9003056058540317540434) (lf 1368227)) (node (lf 50033081278475) (lf 9298059818845317169180) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927727) (lf 107764957872140) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 3309933) (lf 9002758786880050085908) (lf 9887580933094851559428)) (node (lf 1466419) (lf 1135020368882270286) (lf 1466419) (lf 1466419)) (node (lf 1728709) (lf 6715425586424339398702) (lf 1728709) (lf 1728709)) (node (lf 8121147495) (lf 105015709843494) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 1080953530431176720) (lf 127555697704996) (lf 10537312403)) (node (lf 136902151184567) (lf 9150395787665754980368) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869853) (lf 7896071256936496496698) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227553884) (lf 1044942878508122180) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12550627467) (lf 98966985670696) (lf 127555697705002) (lf 12550627467)) (node (lf 1663171) (lf 8855247886883911794712) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 1117012568046501978) (lf 7986798663) (lf 7986798663)) (node (lf 3178765) (lf 891787497707962376) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 1044926379994693644) (lf 10134560903)) (node (lf 56628003266567) (lf 963872585778118714) (lf 56628003266567) (lf 56628003266567)) (node (lf 8634058123378647646346) (lf 9298275991627431346204) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584194665) (lf 860278798225293332) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892706443) (lf 3506553) (lf 1044936278552674324) (lf 13892706443)) (node (lf 8929061901273753084066) (lf 6862873421732043227152) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443482261) (lf 1135019267961356334) (lf 16443482261) (lf 16443482261)) (node (lf 66528440393833) (lf 122607492284458) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838921751) (lf 837759151089598488) (lf 1044956066809085988) (lf 5838921751)) (node (lf 12550824091) (lf 9298023783451228373008) (lf 12550824091) (lf 12550824091)) (node (lf 1056861) (lf 9298059838636526469184) (lf 1056861) (lf 1056861)) (node (lf 2105535) (lf 1099000918181838922) (lf 2105535) (lf 2105535))) (node (node (lf 10805813397) (lf 119857706909736) (lf 891813893235064882) (lf 10805813397)) (node (lf 125907840311429) (lf 8043681219631762702360) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500754985) (lf 14965792804) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490073) (lf 882780298319052808) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 8560172030501967134728) (lf 548875)) (node (lf 1237135) (lf 963877534318641198) (lf 1044943977549987910) (lf 1237135)) (node (lf 8486430125394151096454) (lf 900805692213231644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 1004400582565707784) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 1098986069003108364) (lf 79791760605869319544422404)) (node (lf 32438747488267) (lf 1116998271643877440) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998018190) (lf 900825483422728232) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 105014500835364) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 107214463729699) (lf 801731996492808228) (lf 5570207763)) (node (lf 134702591025301) (lf 9297861653864642740240) (lf 134702591025301) (lf 134702591025301)) (node (lf 2040009) (lf 981896881033134132) (lf 2040009) (lf 2040009)) (node (lf 17249018041) (lf 1004413779524010034) (lf 17249018041) (lf 17249018041))) (node (node (lf 101715094462613) (lf 1134996726496591896) (lf 882806693175001126) (lf 101715094462613)) (node (lf 16980025501) (lf 9298122862643030704144) (lf 16980025501) (lf 16980025501)) (node (lf 1892515) (lf 1080976074177642568) (lf 1892515) (lf 1892515)) (node (lf 1056881) (lf 747672307484426248) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1335443) (lf 3227955) (lf 9003001974662858768392) (lf 1335443)) (node (lf 10805813401) (lf 927840490224205876) (lf 8560280149878373056580) (lf 10805813401)) (node (lf 128106595147973) (lf 7379535384781250838556) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930661) (lf 1098983321566609416) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1812045835) (lf 3162467) (lf 1044916484390027284) (lf 1812045835)) (node (lf 131403384938639) (lf 1135017070347386952) (lf 131403384938639) (lf 131403384938639)) (node (lf 63227757748243) (lf 119860458373160) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905641320629) (lf 122610311200804) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1220629) (lf 819744752043212816) (lf 134148203560996) (lf 1220629)) (node (lf 100617327796375) (lf 7895990169053459496976) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 7896107283534492270646) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 127556168122472) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 112163273539612) (lf 1044926380263669798) (lf 3959660571)) (node (lf 1581241) (lf 810731499300388888) (lf 1581241) (lf 1581241)) (node (lf 7852564549) (lf 9298239987019668127816) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 7305577260705321746440) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 107756703219724) (lf 13221666949)) (node (lf 10773132748219717271556) (lf 112163273752630) (lf 1098999263142969436) (lf 10773132748219717271556)) (node (lf 12175328519691862294538) (lf 1080976071224852508) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 115461539381260) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206980094371930116) (lf 3457393) (lf 909808493555695636) (lf 1206980094371930116)) (node (lf 32439284424723) (lf 1117010366271782998) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832787605) (lf 7379562416274619760686) (lf 14832787605) (lf 14832787605)) (node (lf 7986798647) (lf 1004411579695415334) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 1134996725959720976) (lf 945863679390810148) (lf 10537312389)) (node (lf 136902151184537) (lf 7600878292670588829712) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853197) (lf 7896107285733515526202) (lf 14832853197) (lf 14832853197)) (node (lf 17249050845) (lf 1098986074036666436) (lf 17249050845) (lf 17249050845))) (node (node (lf 1286173) (lf 102259078152232) (lf 909834881834975274) (lf 1286173)) (node (lf 1459205866317692932) (lf 8855256894083166552088) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577798375) (lf 1135043459230433400) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 1044909887320260616) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 111055640805388) (lf 13355835527)) (node (lf 88859811120685952352403462) (lf 1135014320964337722) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120960038027460) (lf 837768490630152232) (lf 120960038027460) (lf 120960038027460)) (node (lf 140753663541480) (lf 1004400583371014164) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 7748515297854340235284) (lf 7600842263877932630150)) (node (lf 1482805) (lf 7600743184681767469072) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 9150404814656219037748) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693423836756623476) (lf 107764957872170) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12282175639) (lf 900809545872900120) (lf 1099005860212703268) (lf 12282175639)) (node (lf 1126004372998078618) (lf 8043681215233716191248) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876645) (lf 1080976073640771648) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 115461539594322) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 131954482479144) (lf 1098979476094484530) (lf 270359)) (node (lf 47834058006599) (lf 927853683625541656) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 122609103093823) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 1044909887320309768) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 8117459179931387346952) (lf 1106053)) (node (lf 8191210140627507527822) (lf 1116988376039227438) (lf 1044950574619754578) (lf 8191210140627507527822)) (node (lf 4899528773) (lf 981870486713860124) (lf 4899528773) (lf 4899528773)) (node (lf 7449976939) (lf 1004410478170505224) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432581) (lf 3391835) (lf 1044956066809085964) (lf 84122371432581)) (node (lf 1433647) (lf 112163609403464) (lf 1433647) (lf 1433647)) (node (lf 5302198289) (lf 1080969471201902632) (lf 5302198289) (lf 5302198289)) (node (lf 68727597867123) (lf 105015306240036) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570453523) (lf 105564055560256) (lf 990883183660941348) (lf 5570453523)) (node (lf 30239992635415) (lf 864770297587630096) (lf 30239992635415) (lf 30239992635415)) (node (lf 136353804779672) (lf 8855364995867386429492) (lf 136353804779672) (lf 136353804779672)) (node (lf 8389615731) (lf 1044957721042681906) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416393367) (lf 85766403588124) (lf 101166210711590) (lf 12416393367)) (node (lf 532543) (lf 9150666003643397701648) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 8043708267617806041160) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 891787497707765768) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3424565) (lf 81366276538380) (lf 872488965)) (node (lf 12953329817) (lf 981891933230809140) (lf 1098986069003436100) (lf 12953329817)) (node (lf 128106595147913) (lf 7896071240443822080028) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639378441399517284) (lf 12818087948) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5033287691) (lf 3178857) (lf 6567788569145960087572) (lf 5033287691)) (node (lf 1974447) (lf 119860458971226) (lf 1974447) (lf 1974447)) (node (lf 14698602707) (lf 1080977167783411752) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 12818677796) (lf 16712114405) (lf 16712114405))) (node (node (lf 29139004497941) (lf 900809545336029200) (lf 1044932977064558628) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 6862999522521609830416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 927853685638807606) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 134153237889140) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107127819) (lf 981891931620196380) (lf 882803388063301674) (lf 6107127819)) (node (lf 12953526433) (lf 1080947480969150488) (lf 12953526433) (lf 12953526433)) (node (lf 15638241477) (lf 1080977173957705806) (lf 15638241477) (lf 15638241477)) (node (lf 3408135) (lf 8559955857719852957704) (lf 3408135) (lf 3408135)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 127550328438796) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 981884785264377910) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314784459) (lf 8855364982673246896156) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 127556167467020) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723147) (lf 3228021) (lf 7231925398996240449556) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 1135026965952036954) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810629) (lf 7600959373956556062766) (lf 1810629) (lf 1810629)) (node (lf 16712130743) (lf 990896932522786854) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 89620398538776) (lf 1098986069003108388) (lf 1237015)) (node (lf 1116994424628740248) (lf 8043618164838932889616) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 121510733389981) (lf 963882482926272570) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007735) (lf 1004423676470984774) (lf 1007735) (lf 1007735))) (node (node (lf 51129505521685) (lf 109962102112296) (lf 909835981346619434) (lf 51129505521685)) (node (lf 13758963909) (lf 918839887300919320) (lf 13758963909) (lf 13758963909)) (node (lf 16040911015) (lf 8855419057754612645974) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 828753600028393480) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 107764488110092) (lf 7305658333200028598407)) (node (lf 1035927981531652258) (lf 112163071459363) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14765629636) (lf 963869282075574312) (lf 14765629636) (lf 14765629636)) (node (lf 7986896979) (lf 882810540257738772) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140973577) (lf 3506557) (lf 8560181044298291658772) (lf 1140973577)) (node (lf 64324987297813) (lf 9297843639466133225488) (lf 64324987297813) (lf 64324987297813)) (node (lf 1540295949585891350) (lf 918839889179967540) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 136905775554793) (lf 122609640030250) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642887) (lf 927831143637172248) (lf 882796790993469478) (lf 14429642887)) (node (lf 16980123835) (lf 927853683088670736) (lf 16980123835) (lf 16980123835)) (node (lf 942187) (lf 9150512907644345892928) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 1044957723861254236) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 810743601377476654) (lf 9002893911361545863218) (lf 188431)) (node (lf 56630687883271) (lf 1117004867975446552) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807456308923179341512744) (lf 105012487356424) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440927) (lf 8560090965708674318344) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 8117477194329896861704) (lf 1597573)) (node (lf 4362346525) (lf 819754099167117364) (lf 1098999267706437724) (lf 4362346525)) (node (lf 4899528713) (lf 7379481341585722294300) (lf 4899528713) (lf 4899528713)) (node (lf 7449960523) (lf 990866690986729480) (lf 7449960523) (lf 7449960523))) (node (node (lf 684626317392527492) (lf 3244381) (lf 134148204101644) (lf 684626317392527492)) (node (lf 61026049777679) (lf 981894675969933379) (lf 61026049777679) (lf 61026049777679)) (node (lf 925769) (lf 927851479636181032) (lf 925769) (lf 925769)) (node (lf 68727597867061) (lf 107764957872164) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013707411) (lf 878285499884830736) (lf 97859890659364) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 981863889644093456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398278171) (lf 9150566944242804670516) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255135803) (lf 107764958822468) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268876937) (lf 819744752848519196) (lf 9002893904764476096550) (lf 10268876937)) (node (lf 1581247) (lf 7084252369413516525592) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 8043744296414825070664) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 74774038544392) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409392645) (lf 3473719) (lf 882786895388639244) (lf 1409392645)) (node (lf 303139) (lf 1116999922052169780) (lf 1098987168515063878) (lf 303139)) (node (lf 15638012041) (lf 7896107269240841109532) (lf 15638012041) (lf 15638012041)) (node (lf 7584211023) (lf 105015306240012) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3178861) (lf 7748380189865518874644) (lf 13624369291)) (node (lf 1974465) (lf 138552156905596) (lf 1974465) (lf 1974465)) (node (lf 133605361377491) (lf 1135026961187029032) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549813) (lf 105014500868134) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836929063844724740) (lf 963859940119330832) (lf 108863999754276) (lf 10182836929063844724740)) (node (lf 106115288719541) (lf 7600869285471334072336) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029609626) (lf 8855401025763917086774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889492573) (lf 1004413780731969604) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12550643867) (lf 1116999920441557020) (lf 108863999754282) (lf 12550643867)) (node (lf 614467) (lf 8855220865286147522584) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1080981572004216918) (lf 7449944167) (lf 7449944167)) (node (lf 3227913) (lf 74769609555976) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 101166210138124) (lf 4764917767)) (node (lf 56628003282983) (lf 1116992774085738550) (lf 56628003282983) (lf 56628003282983)) (node (lf 129206509461643) (lf 8855419025868775440412) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974385) (lf 134153237331980) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 3252619) (lf 9002812830075578630164) (lf 9731956875)) (node (lf 133603213615283) (lf 1135043456478969976) (lf 133603213615283) (lf 133603213615283)) (node (lf 1613973) (lf 9298059828740921819182) (lf 1613973) (lf 1613973)) (node (lf 16577781943) (lf 105014501408806) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 810737553325326360) (lf 1098987168514752548) (lf 5838675991)) (node (lf 32439015923739) (lf 7896071233846752313360) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135028616763637916) (lf 7896107289032050409536) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105595) (lf 1099000917913403462) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875818004) (lf 113262784528424) (lf 1098989367538040874) (lf 10478164982626875818004)) (node (lf 13490495621) (lf 9298023787849274884120) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266164902) (lf 9298276025712291807322) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 8560036922513145774088) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666164743) (lf 3490127) (lf 120958627840012) (lf 22541666164743)) (node (lf 22542605918217) (lf 927847087293972544) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556295) (lf 900819985864507432) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 1004418175557320724) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 3408255) (lf 945837292856688660) (lf 10035172900632860393480)) (node (lf 12416622771) (lf 6715317483540607893520) (lf 12416622771) (lf 12416622771)) (node (lf 14430036119) (lf 918844287226544180) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 12818677802) (lf 16712130745) (lf 16712130745))) (node (node (lf 13745439023113) (lf 981874339165716504) (lf 1098969576328478758) (lf 13745439023113)) (node (lf 2072763) (lf 1117004867438575632) (lf 2072763) (lf 2072763)) (node (lf 1892581) (lf 9298122889031309770816) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 127556167499880) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 837765199141748782) (lf 1098976173398786098) (lf 1319063)) (node (lf 118211393167559) (lf 9298086838244058185752) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915977) (lf 1004384089891045384) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 909828288926007304) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 1098979473275912200) (lf 90119)) (node (lf 1269903) (lf 112163273687086) (lf 107764488437828) (lf 1269903)) (node (lf 127007486173319) (lf 9298239960631389061144) (lf 127007486173319) (lf 127007486173319)) (node (lf 9150666052579048063176) (lf 1004393985495842824) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 40134926082057) (lf 3277139) (lf 945863679390810124) (lf 40134926082057)) (node (lf 1333122667058085924) (lf 981890282822516800) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1071978770998051014) (lf 1080966172666970152) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 105013293449236) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 107212852977692) (lf 9003056024455457079316) (lf 1543675923)) (node (lf 134702322573461) (lf 7895909104260166680592) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711868617) (lf 9298059832039456702516) (lf 16711868617) (lf 16711868617)) (node (lf 16712114361) (lf 882810542271004722) (lf 16712114361) (lf 16712114361))) (node (node (lf 1261021641035644936) (lf 1116982327987077144) (lf 8560090982201348735014) (lf 1261021641035644936)) (node (lf 2072769) (lf 9150512881256066826256) (lf 2072769) (lf 2072769)) (node (lf 1925351) (lf 927853686846767176) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 134155384815724) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1204363) (lf 3506479) (lf 9002956938666584981512) (lf 1204363)) (node (lf 4362346513) (lf 900827139937992756) (lf 8560181070686570725444) (lf 4362346513)) (node (lf 7047028745) (lf 9150395794262824747036) (lf 7047028745) (lf 7047028745)) (node (lf 16846250187) (lf 105012488142856) (lf 16846250187) (lf 16846250187))) (node (node (lf 900803498022609028) (lf 3490145) (lf 891794094777729044) (lf 900803498022609028)) (node (lf 11745419407) (lf 1080973874818842696) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 1135017065582231592) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566708) (lf 115461539381284) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14161240211) (lf 878297594512916496) (lf 120952453414948) (lf 14161240211)) (node (lf 135802102669491) (lf 7379481334988652527632) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694811) (lf 9298023804341949300790) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315739) (lf 122609640865874) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416393353) (lf 900805692213190684) (lf 8560280133385698639910) (lf 12416393353)) (node (lf 175926223028256) (lf 8855139800492854706200) (lf 175926223028256) (lf 175926223028256)) (node (lf 7852630117) (lf 9150566955237920948296) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 6567707497755597504520) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 2818867212) (lf 4630814725)) (node (lf 1466531) (lf 900819991971561526) (lf 1098993765584830546) (lf 1466531)) (node (lf 12175328519692063694914) (lf 927853683893977116) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 122608700391436) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206973497100812292) (lf 3342701) (lf 801722100888190996) (lf 1206973497100812292)) (node (lf 32439284441139) (lf 981902379597906006) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007251) (lf 8855247898978539700270) (lf 2007251) (lf 2007251)) (node (lf 8121147479) (lf 122607895887910) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537345173) (lf 1080971122617221136) (lf 12348915748) (lf 10537345173)) (node (lf 136901614297241) (lf 9297969740255699828752) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605853) (lf 8855301948771138011194) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599029) (lf 1044957722250641476) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698111115) (lf 98960543219752) (lf 12348915754) (lf 14698111115)) (node (lf 1728707) (lf 9150395792063801491480) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 1135026966556016730) (lf 7986798631) (lf 7986798631)) (node (lf 3195149) (lf 909801896485879816) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 91266713174028) (lf 11208302727)) (node (lf 56628540137479) (lf 981891933633462330) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634058124478159274122) (lf 864786790262095912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 1004393986301149204) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 3539321) (lf 101165002752020) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 7084234350616960499728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443285653) (lf 8855401021365870575662) (lf 16443285653) (lf 16443285653)) (node (lf 70926621122665) (lf 12348547114) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84023517546404981246148614) (lf 864774695634100248) (lf 120953527566372) (lf 84023517546404981246148614)) (node (lf 16845856947) (lf 918844284810625040) (lf 16845856947) (lf 16845856947)) (node (lf 761889) (lf 927853686309896256) (lf 761889) (lf 761889)) (node (lf 2056439) (lf 1004423677276291154) (lf 2056439) (lf 2056439))) (node (node (lf 14832378013) (lf 131948911853603) (lf 990893085037396018) (lf 14832378013)) (node (lf 15369543813) (lf 8855337958876459368472) (lf 15369543813) (lf 15369543813)) (node (lf 57731273269289) (lf 122606687084582) (lf 57731273269289) (lf 57731273269289)) (node (lf 3522841) (lf 891787497708011528) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 286739) (lf 3375401) (lf 882780301003620360) (lf 286739)) (node (lf 1826967) (lf 981880387217866798) (lf 108864000065606) (lf 1826967)) (node (lf 8486466154191170060422) (lf 112160655343644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465800) (lf 101164197077000) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 84122371432583) (lf 3424599) (lf 1044943972181000204) (lf 84122371432583)) (node (lf 58827831894059) (lf 1135012670153392192) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 112163071459368) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 122606686879780) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422740499) (lf 98966985793588) (lf 101166210138148) (lf 3422740499)) (node (lf 16443154581) (lf 783705503087001616) (lf 16443154581) (lf 16443154581)) (node (lf 1646745) (lf 1080976072835465268) (lf 1646745) (lf 1646745)) (node (lf 16712016057) (lf 1004418177570586674) (lf 16712016057) (lf 16712016057))) (node (node (lf 10268893333) (lf 1134990677303123992) (lf 891813892429758502) (lf 10268893333)) (node (lf 2072733) (lf 8855419019271705673744) (lf 2072733) (lf 2072733)) (node (lf 1990891) (lf 1117004871196672072) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 801715503818178568) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3277107) (lf 1044909887589253128) (lf 1597587)) (node (lf 10805813393) (lf 927848737702264884) (lf 9003002007648207601732) (lf 10805813393)) (node (lf 110514274869385) (lf 7379562406379015110684) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314408036) (lf 1099000913752653832) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3228003) (lf 81371108507668) (lf 2885787659)) (node (lf 1071961176664227982) (lf 113263389204558) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512453668972421186) (lf 131955086458920) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549875) (lf 127556167467044) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944596496403) (lf 878301992559493136) (lf 101167015542820) (lf 15944596496403)) (node (lf 135801968418983) (lf 8043564121643404345360) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 8855337975369133785142) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 127558315606120) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 927848736091652124) (lf 9003056034351061729318) (lf 6107144219)) (node (lf 17248559289) (lf 864774695634141208) (lf 17248559289) (lf 17248559289)) (node (lf 7852564517) (lf 9298276015816687157320) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 7453151213295266594824) (lf 3293443) (lf 3293443)))) (node (node (node (lf 107762072748165) (lf 3375425) (lf 108856349065228) (lf 107762072748165)) (node (lf 10773348927599102173218) (lf 927841589735833654) (lf 1099005860212736104) (lf 10773348927599102173218)) (node (lf 120410416455883) (lf 1117004868243882012) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 122609640030220) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 3482023) (lf 990873288056324116) (lf 1171471)) (node (lf 63225878470707) (lf 1135024764781297750) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443400389) (lf 918839888777314350) (lf 16443400389) (lf 16443400389)) (node (lf 7986667575) (lf 1004413778718703654) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 1135014318145765392) (lf 990899676335603748) (lf 12147990677)) (node (lf 864792845495992472) (lf 8043600150440423374864) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353243) (lf 8043681238323460374586) (lf 16980353243) (lf 16980353243)) (node (lf 16980549853) (lf 1099000917779185732) (lf 16980549853) (lf 16980549853))) (node (node (lf 15944730714125) (lf 105557411561507) (lf 1044942872669356074) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 7084387477402337886232) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 8855401038958056620110) (lf 15638257863) (lf 15638257863)) (node (lf 3326221) (lf 74774038741000) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 101167015542796) (lf 11208417415)) (node (lf 100617059360903) (lf 900825483422728227) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758972100) (lf 900818886352863272) (lf 13758972100) (lf 13758972100)) (node (lf 1990771) (lf 101165002383380) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 3391869) (lf 8560172037099036901396) (lf 1187857)) (node (lf 29140480991253) (lf 8043465042451602014224) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 7379535397975390371892) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693419988264583272) (lf 122608700391466) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12282159251) (lf 900827138058944536) (lf 134148204101668) (lf 12282159251)) (node (lf 12953542837) (lf 8855337954478412857360) (lf 12953542837) (lf 12953542837)) (node (lf 876647) (lf 1117004870659801152) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 122609640243282) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 136350381572136) (lf 7748515314347014651954) (lf 221207)) (node (lf 56630687899719) (lf 963882480644571160) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129453998121) (lf 122609640030271) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522845) (lf 74774038790152) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 8560181037701221892104) (lf 1138821)) (node (lf 1318945) (lf 1116999921649516590) (lf 115461069832274) (lf 1318945)) (node (lf 57729259987013) (lf 1080949679992406044) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255283307) (lf 1004411577682149384) (lf 8255283307) (lf 8255283307))) (node (node (lf 110510650499205) (lf 3440987) (lf 120953527566348) (lf 110510650499205)) (node (lf 25841409253391) (lf 927851485340483656) (lf 25841409253391) (lf 25841409253391)) (node (lf 925775) (lf 1116998268757737512) (lf 925775) (lf 925775)) (node (lf 66528306159669) (lf 122607492284452) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 82814444134824463330082835) (lf 13691805731) (lf 1044926379994693668) (lf 82814444134824463330082835)) (node (lf 65424633258023) (lf 900799095143464976) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 9150512901047276126260) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 105015306715186) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715631349909) (lf 783715955829489692) (lf 1098979475289178150) (lf 101715631349909)) (node (lf 516155) (lf 9298239956233342550032) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 8855365006862502707272) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 945830694041518088) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 747678904554258444) (lf 1409359877)) (node (lf 12953329809) (lf 1080962877555081268) (lf 9003002008747719229510) (lf 12953329809)) (node (lf 15638012101) (lf 8855301932278463594524) (lf 15638012101) (lf 15638012101)) (node (lf 1639378441600868452) (lf 14965571596) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 2885902347) (lf 3211625) (lf 828753600833699860) (lf 2885902347)) (node (lf 16174817455) (lf 131955086876784) (lf 16174817455) (lf 16174817455)) (node (lf 14430134419) (lf 1117005965339246632) (lf 14430134419) (lf 14430134419)) (node (lf 136905641205941) (lf 14966161444) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 83417800140907063963435012) (lf 900827137522073616) (lf 97863783039012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 7084360451406527102992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 1080976072969682998) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084829) (lf 134155385372788) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6107389979) (lf 1080953531236483100) (lf 909824986230177834) (lf 6107389979)) (node (lf 1597507) (lf 1116976278524985368) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 1117005970976735310) (lf 16443547845) (lf 16443547845)) (node (lf 3457287) (lf 666607518889443336) (lf 3457287) (lf 3457287)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 7248052236) (lf 4764803079)) (node (lf 1368103) (lf 981891933365026870) (lf 1368103) (lf 1368103)) (node (lf 120410282221707) (lf 9298086840443081441308) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911023) (lf 127558314950668) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239495) (lf 3277173) (lf 7305712375291212873748) (lf 3154239495)) (node (lf 102816619602099) (lf 1117024659922944112) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007261) (lf 8043681231726390607918) (lf 2007261) (lf 2007261)) (node (lf 16577880279) (lf 1004423674323501094) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 107212584583192) (lf 990900775847247908) (lf 1677910035)) (node (lf 1116998273120780440) (lf 7379562399781945344016) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16980353229) (lf 1135019268766662714) (lf 16980353229) (lf 16980353229)) (node (lf 1007727) (lf 1044943978019749958) (lf 1007727) (lf 1007727))) (node (node (lf 51129505521677) (lf 109964249595944) (lf 1044943972181000234) (lf 51129505521677)) (node (lf 125907840344261) (lf 7600923333064909127704) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781959) (lf 9150666042126304673878) (lf 16577781959) (lf 16577781959)) (node (lf 3227925) (lf 7231871349203642138632) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3260747) (lf 108863999754252) (lf 1122313)) (node (lf 1035923583015338118) (lf 112163072270400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1080962874132037672) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 1004410478975811604) (lf 7986896947) (lf 7986896947))) (node (node (lf 18143082815497) (lf 3539325) (lf 891794097328144404) (lf 18143082815497)) (node (lf 1387137825643986964) (lf 702640709391581200) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1540295949585793046) (lf 7600923348458071916596) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16712130805) (lf 122610311200810) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429905047) (lf 927848735823216664) (lf 909818389160345638) (lf 14429905047)) (node (lf 1532085) (lf 963882480107700240) (lf 1532085) (lf 1532085)) (node (lf 876611) (lf 8043744292016778559552) (lf 876611) (lf 876611)) (node (lf 1958079) (lf 120959097733212) (lf 1958079) (lf 1958079))) (node (node (lf 516119) (lf 878300895061114926) (lf 9002902918560800620594) (lf 516119)) (node (lf 98531217821735768226848834) (lf 1135019266484961304) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751456828358694338600) (lf 122604673400840) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473695) (lf 9002812823478508863496) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 8560199052099731406856) (lf 1138823)) (node (lf 270365) (lf 819754092724666420) (lf 127555697737832) (lf 270365)) (node (lf 57729259986953) (lf 7379508363183486566428) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960491) (lf 990896930509520904) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 747678904554389524) (lf 7379382255801213173892)) (node (lf 11142112669538808283150) (lf 981894683016511560) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 598033) (lf 963880277192015912) (lf 598033) (lf 598033)) (node (lf 68727329300533) (lf 122608700391460) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161191059) (lf 734172510832263184) (lf 12348375076) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 1080943082922639376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 67626206978123) (lf 9150666023434607001652) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 122608701341764) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416393365) (lf 878301993364799516) (lf 7748524314949199642662) (lf 12416393365)) (node (lf 1564859) (lf 7379400274593406222360) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 8855401035659521736776) (lf 7315726437) (lf 7315726437)) (node (lf 1157563659344281792) (lf 1098953083653816328) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 945837291111350284) (lf 2483134469)) (node (lf 319523) (lf 1135006073083625524) (lf 8560280157574954451026) (lf 319523)) (node (lf 1044945627757707400) (lf 8043681221830785957916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 122607492284428) (lf 7584210991) (lf 7584210991))) (node (node (lf 111061010333835) (lf 3195245) (lf 8117315071340380995604) (lf 111061010333835)) (node (lf 1974417) (lf 1080977171206242382) (lf 1974417) (lf 1974417)) (node (lf 120410953375891) (lf 1117024657037197352) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618513076) (lf 122606686912550) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182836931262867980292) (lf 963877532305375248) (lf 111063023042596) (lf 10182836931262867980292)) (node (lf 101717107974297) (lf 7896017190651223769104) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956382669815962) (lf 9298122883533751631926) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 945863686705791044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 1134996726765027356) (lf 111063023042602) (lf 14698127515)) (node (lf 680003) (lf 7379508360984463310872) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1117010369023246422) (lf 7986815079) (lf 7986815079)) (node (lf 3260681) (lf 801715503818375176) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 882796790993436684) (lf 4765048839)) (node (lf 56628540153895) (lf 1135007172595253302) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478226456770) (lf 9150566931048665137180) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856946281) (lf 134155384815628) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956871) (lf 3375481) (lf 882806691967041556) (lf 9731956871)) (node (lf 102816619585683) (lf 1135043458626453624) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007189) (lf 927853685101936686) (lf 2007189) (lf 2007189)) (node (lf 16577650871) (lf 122606687453222) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 878300893584719896) (lf 990907372917112868) (lf 3691175955)) (node (lf 67623924949035) (lf 8043645186436697161744) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 8043681241621995257920) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 1004418179181199434) (lf 2105591) (lf 2105591))) (node (node (lf 10478164982626875817996) (lf 117658683621416) (lf 1098993765584617514) (lf 10478164982626875817996)) (node (lf 125907571875973) (lf 918844285347495960) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 9298276037806919712880) (lf 1908841) (lf 1908841)) (node (lf 3277079) (lf 747672312182259720) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40133852209159) (lf 3211601) (lf 127555697704972) (lf 40133852209159)) (node (lf 57727112241189) (lf 927848738507571264) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197556239) (lf 1116992771199516712) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577896691) (lf 990896931314827284) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956873) (lf 3441023) (lf 8560280123490093989908) (lf 9731956873)) (node (lf 101716973740181) (lf 7084252365015470014480) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 7600959377255090946100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 14966161450) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143619751945) (lf 981891931351760920) (lf 828760199111524390) (lf 18143619751945)) (node (lf 1581237) (lf 1135019265948090384) (lf 1581237) (lf 1581237)) (node (lf 1925349) (lf 8855419045659984740416) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 127558314983528) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 864786796906020910) (lf 891820490707484740) (lf 1319055)) (node (lf 127007486189767) (lf 8855401009271242670104) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803301) (lf 74771018842120) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 945857085945036808) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 7305793433487435923464) (lf 155655)) (node (lf 1564827) (lf 927837191689322542) (lf 1098986073566904388) (lf 1564827)) (node (lf 8486466157489772093634) (lf 819740897712603164) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621465828) (lf 105012487602184) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 79791760533807327459983364) (lf 3293523) (lf 1044942872669356044) (lf 79791760533807327459983364)) (node (lf 1333122667058085896) (lf 1080969474624847936) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 999912930287337614) (lf 1116994970222805032) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 122605479493652) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812111379) (lf 89620667195420) (lf 1098959680724369428) (lf 1812111379)) (node (lf 12416622741) (lf 8043483056850111528976) (lf 12416622741) (lf 12416622741)) (node (lf 14430052505) (lf 927853685504589876) (lf 14430052505) (lf 14430052505)) (node (lf 17249018089) (lf 1004410480989077554) (lf 17249018089) (lf 17249018089))) (node (node (lf 1261025489527685128) (lf 1116999920173121560) (lf 801732000385220646) (lf 1261025489527685128)) (node (lf 1482909) (lf 9298086833846011674640) (lf 1482909) (lf 1482909)) (node (lf 1990887) (lf 963882483865796680) (lf 1990887) (lf 1990887)) (node (lf 1056889) (lf 666607512983797768) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1335435) (lf 3522863) (lf 8560280116893024223240) (lf 1335435)) (node (lf 270353) (lf 112162266964020) (lf 891820485607211076) (lf 270353)) (node (lf 12101532526851584983048) (lf 7379517370382741323804) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 137454927306954) (lf 122604674187272) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 1138699) (lf 3514795) (lf 945837291111481364) (lf 1138699)) (node (lf 16040452263) (lf 1117002671837872200) (lf 16040452263) (lf 16040452263)) (node (lf 63228026216531) (lf 113263388508200) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 122609640030244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 810737552788455440) (lf 127550328487972) (lf 14161436819)) (node (lf 101717107859607) (lf 918829991159250960) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191374874) (lf 918844287360761910) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846315707) (lf 120959098355804) (lf 16846315707) (lf 16846315707))) (node (node (lf 6789122479188201341064) (lf 900805692213452828) (lf 990883184735125542) (lf 6789122479188201341064)) (node (lf 1441222253865320480) (lf 9150287705672744402968) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315693637) (lf 9298140907827865796680) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 828743704423596040) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 97859890610188) (lf 10000343173)) (node (lf 29139809902597) (lf 900827140072210486) (lf 1044956067077619804) (lf 29139809902597)) (node (lf 12175256455500754599946) (lf 963882480913006620) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 108864469516300) (lf 16175194347) (lf 16175194347))) (node (node (lf 1206980094371930122) (lf 3285391) (lf 101165002211348) (lf 1206980094371930122)) (node (lf 32439150206995) (lf 1080981569252753494) (lf 32439150206995) (lf 32439150206995)) (node (lf 1728661) (lf 9150395804158429397038) (lf 1728661) (lf 1728661)) (node (lf 8121147447) (lf 882810541465698342) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190661) (lf 1116982327450206224) (lf 134152767569956) (lf 99516071190661)) (node (lf 136902151184565) (lf 7379517363785671557136) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389369885) (lf 9298023806540972556346) (lf 8389369885) (lf 8389369885)) (node (lf 16980599005) (lf 107764958199876) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698373275) (lf 100066497314856) (lf 134152767569962) (lf 14698373275)) (node (lf 1613893) (lf 9297969744653746339864) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1117024662674407536) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 945830694041714696) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 1098969576328445964) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 1116994973108994106) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849541) (lf 1116988373152940072) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194345) (lf 105013292908564) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706439) (lf 3187075) (lf 1098979474081218580) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 7379382255796850196496) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1098999269451923604) (lf 9150666020136072118318) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872528070710259515496) (lf 12819300394) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893331) (lf 864780748853870616) (lf 1098999263142838308) (lf 10268893331)) (node (lf 16845856923) (lf 7600959357463881646096) (lf 16845856923) (lf 16845856923)) (node (lf 193522637176864) (lf 963882483328925760) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056431) (lf 1044950575089516626) (lf 2056431) (lf 2056431))) (node (node (lf 14832345237) (lf 131952334995496) (lf 1044936280565940274) (lf 14832345237)) (node (lf 8412634141899923931268) (lf 9150485864056349065240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738601) (lf 14966784063) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375389) (lf 909801896485928968) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548883) (lf 3424553) (lf 9002893888271801679880) (lf 548883)) (node (lf 1564815) (lf 1080959579020197934) (lf 1098987173078532166) (lf 1564815)) (node (lf 8486466157489704943750) (lf 927827290380107804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621449416) (lf 105015709597704) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 110510650499207) (lf 3490135) (lf 1044950569250865164) (lf 110510650499207)) (node (lf 10994736874783047434250) (lf 1135012667535679552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 647241) (lf 927847081589604392) (lf 647241) (lf 647241)) (node (lf 9224480056519836713138) (lf 12818137124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570224147) (lf 107214597963811) (lf 882796790993436708) (lf 5570224147)) (node (lf 1098979476296319124) (lf 810727101253877776) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2039961) (lf 1117004869854494772) (lf 2039961) (lf 2039961)) (node (lf 9445854497302812360888) (lf 1004423675128807474) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715094462601) (lf 1135014318682636312) (lf 990893084232089638) (lf 101715094462601)) (node (lf 1135012671697354908) (lf 9150566924451595370512) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1925315) (lf 1135019269706186824) (lf 1925315) (lf 1925315)) (node (lf 1056833) (lf 101164196659208) (lf 1056833) (lf 1056833)))) (node (node (node (lf 7158066364012550996100) (lf 3309875) (lf 9003056017858387312648) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 963869287243235380) (lf 1044942872938086468) (lf 12953329821)) (node (lf 15638012103) (lf 918839887569354780) (lf 15638012103) (lf 15638012103)) (node (lf 1639371844329750628) (lf 105013292728332) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5033271307) (lf 3309923) (lf 1098959680723779604) (lf 5033271307)) (node (lf 1581231) (lf 113263389466702) (lf 1581231) (lf 1581231)) (node (lf 12470512451469747699730) (lf 136353133035560) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028069) (lf 127558314950692) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29138736029715) (lf 864780748316999696) (lf 882803388063301668) (lf 29138736029715)) (node (lf 135801968320663) (lf 8855220860888101011472) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 9150485880549023481910) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 12819300460) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644179) (lf 963859940924637212) (lf 1098969576329019430) (lf 3959644179)) (node (lf 1581217) (lf 900803493189976088) (lf 1581217) (lf 1581217)) (node (lf 6778560549) (lf 963883583645859918) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 7748299118475156291592) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3408193) (lf 115454224138252) (lf 1105927)) (node (lf 10773348921001831055364) (lf 963870386754863158) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129206509478091) (lf 1135019266753396764) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 120959097602060) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 3539313) (lf 1098959680723828756) (lf 3154255887)) (node (lf 63225878437907) (lf 1135024766928781398) (lf 63225878437907) (lf 63225878437907)) (node (lf 14161584277) (lf 9298023799943902789678) (lf 14161584277) (lf 14161584277)) (node (lf 16712130803) (lf 945860936248999974) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147925125) (lf 734172511369134104) (lf 1044942872669356068) (lf 12147925125)) (node (lf 1116998273120780468) (lf 8855256889685120040976) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832853149) (lf 8855337977568157040698) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975708) (lf 1004413780866187334) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129237069845) (lf 105564055535656) (lf 107759387836458) (lf 51129237069845)) (node (lf 11953940559313576148996) (lf 7379535382582227583000) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 9150666037728258162766) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 1098953083654012936) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 882803388063301644) (lf 13355901063)) (node (lf 127005875364007) (lf 900825489529700416) (lf 127005875364007) (lf 127005875364007)) (node (lf 14765629642) (lf 112162266054696) (lf 14765629642) (lf 14765629642)) (node (lf 7852679251) (lf 105015709696020) (lf 7852679251) (lf 7852679251))) (node (node (lf 9346855575561) (lf 3416479) (lf 9002893894868871446548) (lf 9346855575561)) (node (lf 64324987412517) (lf 8855121781696298680336) (lf 64324987412517) (lf 64324987412517)) (node (lf 1540295949585891398) (lf 9150422829054728552500) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1693423836756623464) (lf 108864469516330) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 14429642899) (lf 112161126023192) (lf 801731996492840998) (lf 14429642899)) (node (lf 1581243) (lf 9150485859658302554128) (lf 1581243) (lf 1581243)) (node (lf 942183) (lf 1135019269169315904) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 1099000918718709842) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 138549404860456) (lf 8560172053591711318066) (lf 221199)) (node (lf 56630687948871) (lf 981896879154085912) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500509225) (lf 122610311200831) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359007) (lf 1098953083654062088) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 891787500258377736) (lf 1204357)) (node (lf 2214830105) (lf 1135002774548742190) (lf 1044956072177893468) (lf 2214830105)) (node (lf 40136939708425) (lf 1116978477548240924) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 1004413776705437704) (lf 7315742795) (lf 7315742795))) (node (node (lf 110511187370117) (lf 3490139) (lf 127550597431308) (lf 110511187370117)) (node (lf 61026049810471) (lf 927851487487967304) (lf 61026049810471) (lf 61026049810471)) (node (lf 647185) (lf 1135012667535654952) (lf 647185) (lf 647185)) (node (lf 68727329415221) (lf 12819300388) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10134659219) (lf 136350381572163) (lf 91266713174052) (lf 10134659219)) (node (lf 65424633258007) (lf 112159850037264) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 8855401024664405458996) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 122607492759602) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805780629) (lf 878297595318222876) (lf 8117450189224807006246) (lf 10805780629)) (node (lf 516151) (lf 9298275985030361579536) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 9150512912042392404040) (lf 1597603) (lf 1597603)) (node (lf 17249018097) (lf 990866690986311688) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 801722100888010764) (lf 2483101701)) (node (lf 864779649611399312) (lf 1080971125033140276) (lf 1044943972449714246) (lf 864779649611399312)) (node (lf 13490495625) (lf 918844285615931420) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 105014500835340) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 3309929) (lf 7231871355800711905300) (lf 5033517067)) (node (lf 16174669969) (lf 136353133387896) (lf 16174669969) (lf 16174669969)) (node (lf 16309248211) (lf 1080981565829988392) (lf 16309248211) (lf 16309248211)) (node (lf 16712114357) (lf 134153237332004) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182728842672787832836) (lf 112163273441296) (lf 1098976173398310948) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 7379508356586416799760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 1135019268498227254) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019293) (lf 1004411581708681284) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537361555) (lf 1080971123422527516) (lf 1098976173398310954) (lf 10537361555)) (node (lf 565315) (lf 1134990677302902808) (lf 565315) (lf 565315)) (node (lf 134155989721284) (lf 1135020369486250062) (lf 134155989721284) (lf 134155989721284)) (node (lf 3178761) (lf 9002677715489687502856) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 134148203511820) (lf 2617368583)) (node (lf 30239724216359) (lf 1080963977066709046) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 8043744272225569259548) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 12818677772) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723143) (lf 3309941) (lf 8560090972305744085012) (lf 5301723143)) (node (lf 100617462112403) (lf 1135039058432458864) (lf 100617462112403) (lf 100617462112403)) (node (lf 1810581) (lf 8855337970971087274030) (lf 1810581) (lf 1810581)) (node (lf 16577880247) (lf 1044940128051331110) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 783715955561054232) (lf 1044943972181000228) (lf 1677910023)) (node (lf 1116998273120764056) (lf 918839886764048400) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 14832738461) (lf 918844288031850560) (lf 14832738461) (lf 14832738461)) (node (lf 974959) (lf 1044957722384859206) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 13691543592) (lf 945866977925742634) (lf 51129237020685)) (node (lf 112713432342661) (lf 8043645190834743672856) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 9298239994716249522262) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 7305658325498614562824) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271623) (lf 3293515) (lf 111063023042572) (lf 13745036271623)) (node (lf 1035927981061849222) (lf 112163071483968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 1116991671687872552) (lf 5302214727) (lf 5302214727)) (node (lf 8255332435) (lf 1004411578487455764) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140957193) (lf 3359103) (lf 9002902902068126203924) (lf 1140957193)) (node (lf 1387172460461703204) (lf 6420169578360718196752) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14430134471) (lf 8855301945472603127860) (lf 14430134471) (lf 14430134471)) (node (lf 16712130793) (lf 127556167467050) (lf 16712130793) (lf 16712130793))) (node (node (lf 7896026202252887867526) (lf 963859940656201752) (lf 990883183660974118) (lf 7896026202252887867526)) (node (lf 12550840477) (lf 981896878617214992) (lf 12550840477) (lf 12550840477)) (node (lf 876579) (lf 8855401031261475225664) (lf 876579) (lf 876579)) (node (lf 1827007) (lf 122610311331932) (lf 1827007) (lf 1827007))) (node (node (lf 10551816850932691550222) (lf 819750800632234030) (lf 9003001997752602951730) (lf 10551816850932691550222)) (node (lf 98531217785703672605851654) (lf 7896134288639582126104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 666607515869544456) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490079) (lf 882806691161735176) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 9002920909869565952008) (lf 1204359)) (node (lf 2214797329) (lf 878301994975412276) (lf 1099005864776204392) (lf 2214797329)) (node (lf 7047028805) (lf 918833290499489820) (lf 7047028805) (lf 7047028805)) (node (lf 8255266891) (lf 1004423672310235144) (lf 8255266891) (lf 8255266891))) (node (node (lf 900799099506311300) (lf 3375457) (lf 81366679322644) (lf 900799099506311300)) (node (lf 11142328850567594852390) (lf 1080973869248479267) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583899665) (lf 981894675969933352) (lf 7583899665) (lf 7583899665)) (node (lf 13724936103172250681444) (lf 108864469516324) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013723795) (lf 89619861667856) (lf 107756703268900) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 1116971880478474256) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51133398212635) (lf 9298276004821570879540) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 122608835559494) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715631349897) (lf 837759151358033948) (lf 9002902911963730853926) (lf 101715631349897)) (node (lf 1564855) (lf 918820096091324440) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 9150548940839411433544) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 666607514057605128) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 81371108376588) (lf 4630618117)) (node (lf 352291) (lf 1135014320561684532) (lf 990907373990936658) (lf 352291)) (node (lf 1663051) (lf 8855337961075482624028) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 12819300364) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944059559947) (lf 3244397) (lf 8560036929110215540756) (lf 15944059559947)) (node (lf 16174817425) (lf 1080977173353726030) (lf 16174817425) (lf 16174817425)) (node (lf 8929206034056095482002) (lf 1135039055815114792) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 860285396503117862) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331460) (lf 981874338628845584) (lf 115461069619236) (lf 10182836931263069331460)) (node (lf 136901614297269) (lf 8043591143241168617488) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 7379562422871689527354) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619436) (lf 1004418178778546244) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12550627475) (lf 1135014318951071772) (lf 115461069619242) (lf 12550627475)) (node (lf 1614019) (lf 918833290231054360) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1135024767532761174) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 101164196855816) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79187223900077411688054791) (lf 3227973) (lf 945847186716147724) (lf 79187223900077411688054791)) (node (lf 56627600613383) (lf 1135014320695902262) (lf 56627600613383) (lf 56627600613383)) (node (lf 8043708269824413548682) (lf 9150666010240467468316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211049) (lf 105013292859412) (lf 7584211049) (lf 7584211049))) (node (node (lf 13892722831) (lf 3424633) (lf 891813891221798932) (lf 13892722831)) (node (lf 133603213631667) (lf 5756068777307456864272) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443482309) (lf 981896880630480942) (lf 16443482309) (lf 16443482309)) (node (lf 9150697582724241866934) (lf 1098983323579875366) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 819744752580083736) (lf 1044950569250865188) (lf 5838659603)) (node (lf 11585104751532957909018) (lf 8855301925681393827856) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827031) (lf 8855337980866691924032) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 1004423676739420234) (lf 2105583) (lf 2105583))) (node (node (lf 10537361557) (lf 117653516083240) (lf 120953527566378) (lf 10537361557)) (node (lf 15369609413) (lf 7600959361861928157208) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642343) (lf 122604673818632) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375385) (lf 9002758780282980319240) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666230281) (lf 3244369) (lf 12348915724) (lf 22541666230281)) (node (lf 57727112241161) (lf 963875879145439267) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920480632667160590) (lf 1135007169977434152) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16846332147) (lf 1004423673115541524) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715081) (lf 3473791) (lf 990873289130475540) (lf 10805715081)) (node (lf 134702591025331) (lf 7379400270195359711248) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761481) (lf 8043681235024925491252) (lf 1761481) (lf 1761481)) (node (lf 17249018101) (lf 134153237332010) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330320810210796666888) (lf 1080953530968047640) (lf 7231925408891845099558) (lf 10330320810210796666888)) (node (lf 12953493661) (lf 7896134284241535614992) (lf 12953493661) (lf 12953493661)) (node (lf 1990885) (lf 9150666030031676768320) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 1099005865245966440) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 900815593925050414) (lf 945863686236028996) (lf 1564833)) (node (lf 113812943986823) (lf 8855419023669752184856) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506789388489) (lf 105012487553032) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227941) (lf 990893082218823688) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p38761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d962ae9364a6bb08a49ae40a58aba029299cc24326714bb62ec92eca70b1e3c92753178c424c5a975c3c325d54bd634692f4a5130edc94453838b524a6a943c245250d4b2e1ca92caa57f0ee495f52d38aba4b4a156c3a1055912362b0848c87cf0efc1f345358aba14d2232c3c308c9117e1e1845e88bb0f0c22e44878ac2121a242c5610909122e2b0848a86670e7c1994337873e0cda19cc39f06710dae1ce836a84ef090c13b4273848609ca13cc24304f10b8612282e085cb091417244bf878a12fa138c24304e110361e0840c89fb157c27e4331873e0cc219ac39f06690ba612282e885c7091417142e7848a0b9a207c3c1081d102e1e0840a880f0f04203440987821022230c3c308c1118e1e18462a6c7192c92c453d8aba14f229cc55d0a7114de2ae85368a77157429d5255878649529afc3c126c54d0e1a2935e8b2f165c9a1528d873e4a32318c2430c614e06023933b02a14dfe0c1937d91461f8647087e084eb176413a47f18fe207da9bdc043079d4de60859344a6ef16c430393758b0e1af29b9c2d1105320a447388d10d414dc64288283101f2384407536f907a223e453888e9073238441c536d8d420f3c43188d6a6d704249a253698fb2235a9b3c5d70b9e1c3a9b2c1c501490aae3bc82ab04254d8e03885d9081d039607280e1005d0f3e1db83cea6c3162401192dca6bf0e7c369816b06694d763c78566a6b706ac0ed5359838a036c10947ed90b21fb2968c22925a14d5e11881a6a6ab173c30553538c92191c2cc5351873e05ac198534f9146237e47088dea69b173c303534b80ca011c04d5349a5fe216a9a3c75d0eca1d3a9a2c3b7008604ec98683ce97cf2f9c03f8b6ea5a31e3c2b392d107514d0e2c4802304ed4d060fc8203034d4cfe30c80ad0af20a3c458881b9096206a99ec01b0046026a99dc01f01354ce60328276a66f175c2e9877885a3090416853358456069a963c793258d4cce2df80550bea022c45bc8b70f7f22743df5331808e066c050532f866e05ac0b880a0a65b090c2e78272a657033c15153298efa1a6c3a05327a63e4c9232ac5a10be9194632a86510b314c9611f80ad05214c8e21185a1079d4c8630c823f015a4c24148931fa4ca1f0a98ecdc10a82372298dc77f0e81497e1dd862124be4c5a98cc03f07a14c5e11f80b705210f462d383d08f43169c30c83b7047e02b401f87a090c722744315315821601041799283262749ec09d47d9913a1f62988c6690cce1de2987c3b703ae4a24961930d90ca1f6e42587daa61716142c3872ea4b7176492d43a78f060e9a1e6c3b70b4e0f32984c0ad25494c1e2d48619047e02b494d828f260b49943fd53038ce2042409d82d125fe1f4a980c71d0f221de2384c3c10ac2157c20746f98df21c243bc52ff91ce20a297ec23125f7037c08052f9a31609ec89c52f7a5ee16b42d49232a5ef45442d29152a5eb049c25f431d872e0c72979c039079a021c978c7b910b9493e1c9924ea5df00e41e64275848601c41538274a5db0c8492d52eb837a06e422f52e9894212545b952e787261e2c96792d525cb213440ec8f910394b8e0ff820f02014b8645087e991de1fa238ec71f0e3a166296fc6230cb14b761218274a4b7090c92d52db8c4a118422e80270e4a166296cc5b10e06181a96bc1ad0a514b5631e8257054512262b080e909114b4e39284b70a714b4642a88a5914e2292967c397249d4b361cb82570c7a0a8c0f9831ea5971c6c0da835ea5930e7439592c78c8e1de2962c55d073a1cb43bc529f8af24a7c31952c385e2042409e52c18b46094295fc5c700ba0fe295ec27b2577093c95cc089256f1ff43dcc8e90f714ad60bc808aa5671c8c3bc52b18f261d3a957d28b0ffd4ab60c192ab911623e43ef52a98502093a953c73d0c654a9601992a381ee031245fc85f0f4f198c3d388bf0c5d0f261db83c8a54315e494fc8bb11ce22aa94ec73d0d45093611d824ca53708ec01e8252a533185c3175297876e0f4294ac6190c5d4a4e1e692918c664a3e42f928b91b622fa408d28b10211eae3d588d50d451e8614888110f42216c1e8528d8dba05d419a486f90de4a2e473885aa51316ac02183d0a50f1a2c39682e6a50b042c09e52838b5a0bcc1295281843a07dc2b387ef11f2227a93fc3bd0cde042c258527d827a49ee40087d7918e1f5a37ec86f11ce1f0a379c6f30dfa1de293cc1d7019549de0ad86c5030e1bbc93ac7e3114e238a939c43b014549c61cb81590d8e0c7c377883511f22372052c7210a71028e0528013014518d637b87070ef118c62e7832700da09da2b5c6350ad618c2937c6170c6549b62b685f2822f046408b82128913195c244526b8ac21222934c65b0c11499e473886e90cf1e8443348b390ce239c459526591ce2042931c3ab06ad22163d58884916b16fc1fb47a38f4622d2416c7ab1059498643988db1105497e22487af103121de43788e71175202647488088f5f1ebc43b525da1460c1c89c480791ce201a415c82b102b236c40a416f82de05cc017416982e205b4017416782d2059c017525b80e209da92cc55d089a122292bc84111f223aa1d4c393075149560dc81bd08c5093e11d824ea4a712845b243cb876e0f2a928d25124a600cc01b9032a4a749447cf803d1f0d494601a803b00823e22927c229074d) (ReplayFast.packedGroup 6 0x50de08d82e0a713159c9c48740907f20fc4575435897e139aa19c3c5078614daa18c557040631daa17c6cd063950b600f8150a84f1134a13542ba842061aa14c1c10425509e3ad875f284b14ec102926aa76b152c9da54238fd6211aa10c7e10f69507e102853aa83b00fca0dc3cf28330314a0bc7cd10c950563d68818a82719b43fa54118f462172a07c54126b95036023932b005d502e995809aa8134e242b354078fc2501642883a8a7731c849dc53b384360e9c42a88a52765500e1ff848aa803224c45053ff875207749fec7eb10a94fee2aa8472a7f3196c16053f79a2a0f3a0aac15702aa0b449fac82d0f514fce0db81b9005d4fc60ac8186a7df084c19582aca7db18cc9f5c7cd11891b5636a87788d0f1a1c3bc53e98bea4f9e3d187fca7cb4e1c23853e3807e03229f0c76d05594f7e0d5871706c14f763c193db87521d0c9ecc8c7109d4f5e9b1844d01ce038c29b84b9005d4f563fc888d09e94f2e0de93b8a74f4df40c3539b829607a245ec7a31179346e1288d15900a2192687c20b034d340e1d4939f030d33e60b4833699df1cb429e4c258d9a058c27a4bc58e2e06ac1ca85470f02087444f88a110821fa4463836106be076c0ee87430e824a4c05686190ce2042431788bb24ca4bfc3fa828f05a21b2c32187f6968705ac19a4a3b8fc2060a3f6c7ed11e928e6677838d184a33bc5e28d0f0f2628ec51c939b1686127424b8d031a2a192c33585ff0bf21c7467c853f0a864f549d38d1a99f34f2c9688cf8a7ab14fc963c6ad0e9d33be687939b168612746818cef1a3f14fc9d04cefa79633e49cd8b43092e34546878229074a215442592c71a3e0de467787170aae11bc21f844d1a364f4e0da8528a7370af45e252c7a79633e41148d1f178a30942a383a510aa212c15e939b1686340c24b8d0f1a2a4b1c9e8c3d308d94b1e21f844d258e346a9e7c16b066d4f3603292dca7970aec5e253c98b9e4b729e3c1a501454f160ad8186a78706f429d53c18bb210329dfc20502014ef60d685451a3b1c542944bc59a3a2f14687849b1a064eee2aa93a0a773113429d53b181324bf2675c5a9198f4e0c9578632978b343c9d893b9178931de115814503d12f1667c8d1d1a3e1dfc11483a9109a207442887e110ae0e4c63b849b094212546818b431a2a08b497d809906ae126c68184a11686125468a822d25f602645e2809500ea037c3bf8379056233bc66387170c7a22bc35f8ceb054607cc0c34ceb947628e412a825719d60cdc101816908a202f29dcc38327614ede2268488a76b11340e3872d0a754ec66128d1d276233e49d68855114a347c9d9c54726b94ec615c84a116854ebe3f28898a75b086c9d5c78d07514ea63e78854a74f4d4c1e984690cd6114c2fc8598a74b1ae43a753a38b62182a9d0c3d308e5233e42b88cea73f1f8c42a539da656027a9cdc49b093a347415e8b42a7330ae405153978c8a0a8a9cac5cf26714e4e1b782e6a7231c54293538f827a4e3600480c8a717231c4565389918e228294ec15b25394d6643187eea67f1864992933390361fca997c7f7113d4cae030806304254c8e3d687eea62b07dc455530f8c96122a981c01d01354bce2d5936ca5df0eac96dc50d06ad4b3e325866aa58f1c5496b52c38f024b062a38566a57b049c34682e6a53b1f840c352938e8216943a142ab87420aaa941c23f267d49e61db9292a4bf0e7c9974903883a4cca480c241260523fe1db92f291fb00dc95e48fb807649e247cc5a5253923de2d292a691df15749ac48ed80724c8a38fc71f258d23a605b925e91cf0e6499543a787260e9a470c23b26290f461db83d091b70edc97748d580864c3a45ac3b9116923360209282914f08ec960489d8f1e4b3a44bc3c325b5216602192c2849708ec12542a187320a82148c23f05210a3e11f828e87eb0ee41fa43f987720fe218fc397063d09a611e826884cf08f4133426b847a09aa151c39905450a761cc829c88930eec224431b872e0c6a14fc399053d094611d825084a708ec12942d384820b4a1d2c393074912be1de84ae87ef0ee41fb44ad877a12b23e8c8590fa1215e42c885690932164424483f90b220fa413c859104d1f9642c87e483ef229c0fb47eb914e1faa43dc8a710f5212e45388968f9f229c3e747e3914e1f8a008c84b0021201642588048f9b212c3e647c190961f02418c84b10611eb644e87ac8f9722743e54887913a221a3d8c8cd0f61232e46688ca90472334411411591c20452419c8e110652236470888c90db238443648c791de23b2449c8ef1125210e47788428fef23e43fb47b391f21eca448c8f91121222e47c888a908323e4420483591f220d20b2c8c702c922c646388d49137236c44d487f91b621fa439c8db10e51f1e46d87c690fb23a443e47f591ce1fd23cfc8e70f3d220647388808eb323fc3ac48af92061d62456c8fb0eb122ae48087588ff323f43ac47f791ee1d622bcc8ad0af11fd645585788fe722c42bc47ef915e15e20fbc7f703ed1f763fa81f68fa31fe40fb47b58fe607da3d9c7ef03ed05963ee8164822b1f4408a405f8f66017a3d8c7b500bd00463d880108f5b1eb400847a98f5200423d2c7a500211e7e3cf8010a70f11cc231435f872a0d7a1b0c39506c1111e1dd844688970eec225444587761112258c3bd0961)) (q (ReplayFast.packedGroup 6 0x16fc331950ca4df112c064854524dd543e1d0839b0581543620c85f2916f022445b85f2aa17219c1fb550988ee1122a83c0ad100654163e592a4aa0716fc2f953e9a7d2230a45ec59d0b7e106433185f3117a18ba9f4c7cb29c90c3618693e929661dd43b1950187420e6c971866b058153fe40c87cb29a953f61d0839b25c60b02a7dc5130cde1b8435054f9815a3baa999c039079e4bc404453178c424ccc98b4f439e86168c2d08e9a9e873d0c2d78eaca9ef044c3cf54f582b60494a79d275030553c602a808aa9df1b841a88f1aa9db163435e54eb82f253329fbc04527ee094213cc2e305c2161c00f8278a9d30e741cf8f4b29ae3c12a73c6191ded539605680c4a9c7223c45554dfa7ce17caa67c6190fe94fa6481830c9dbf18842244869910a21a276dc5a327d2229a769c0d903ed1ee604587b90ffa093a767c10905da533a763c5ad1efd3b0e3d688029d7f1dac10384c309a614e2481c39f07424cb2186c90306193a2e94b8c7310c9333e3fd88030ffe499c3e5928b0892031424c862e998f4ff40ed4a8f80ce1032481d4df199e1fec97f88011162240c1758e8b0082200c3ec813d02763b1c5478ecf1dbd2a3e547821b12060bac66386a30d421e0c1d48ec310a20bec41c8ebf28f20b42763ce8b1db63b4c2d785ad1d8e137c76f4ccf9d16010448182eb199e094a76dce8b04763b3c76f88cd1d9e3b7c663890305d620044588edaa9c310d43064ecf9d16010448182eb09b23b1c2d78ecf1006094a767ce8b0b5e01046c1c863252d351e20f83ce9a4b06741aa4a8f9d162a3c667c5af0b5a3b1c26c8ede951f3a2c186804112060bac129880329c23b7c76787d912060bac745804129be04f409d821704760e741c8839f07420e6c35b86bb1b062a3c6a38d25199e51e40d58159107a07dc06a80d10f593b3ea708edf29c6240c1818ebf0cf6131476754e3a9c23b7c745890305d60c3402082531006218c3ec87fb1102537c09e84d5061a537c74580411da6151494b84b11d8e133476754e19d16240c175830d0082094c40088b1198e53847698edb91f23b6aa70ce8b12060bac186804104a6200c431928909a63b1a663c671198e3afaa6fc10b02123b3c75f8ebb873a0e7c093c1270d1a0ba2731c4391c6f01241f34cc7873a0e7c336866f05d2049c767430d9c6e398c4818edb29be3a2c1868edf0b5a0c0475f82eb2706331c3ff873d251618bc75d938310061f2c3fd9265007a4c1c99280ad29aa0d6c31e80c50432239c0ed87eb1049331ea6f8e8b12060bac66354df8c323aeaa6ec24b29b7200c3e580c4904f209c45754d982764da435054d78d060b8aa6ac0ad0191534e30c9324a9a31f1c3ff536fa6de5222a67c13b24f6229aa66c6e106a1532e20e85bf00aa0fe2a64c041298f04ec93d8250a98b136438754c3882a16fc32a5483808a520aa60c5cd08192f1e33d8113095d2f065e08541178d52d612886a119d322c440049039d1652d41cf89030742330c1ce8ce91d16530471b8edb1d7600f49c1828d0516200c3ff87cb25160e741cd863301921cc40e5838ea983530476f85ad1d15530674585af09b23b1aa5dc13b0fae200412954b98ce21a8276bc5ad0ce2380e35088d991b231ce402825292070e7c1cd8ec3069a05e474594bb0dc252e40ce870d034a14247318ed71c0601042d18281120631cc3668163291252fe9b784f4a97b143c1a654bb873e0e6c1a78ec2a96b52d475f839f07360bbc76194b71dbd52e6a5a8ebf073a0e7c1cd8e8b05da0bbc7618e631dbe0d341a781450d620e3aa5bc705069d52d61ce839f05c650dc3418e631dbe0bcc74554b3873e0e84a58c06504e152be1ca87170fed36566ca84a1092a2d9a6cacb6d092e3652a56c04529570f24a54cd15049d529e24e848f16fd1a1e3458686a94b1b1c162831aa9471c5c3a154a1817211b295bc08b256e0942a4fc0530072022c97883caa93b1b140ad87870446060c3ef87e31116238c27a86ef07d2526e2ee843ca933071c3968538a7131e049c4549781b603740175495837206dca49c093011a00ba9d4d3a9075152460d5948f8e2e0d7aa46c6db0671522e1e984e6a9131b340b1831ea90f151c0ee548582b61b1427954838b5e0f3aa11c1ab284552062a08dc2a847508c9ef4dcf82d200bc16b83349b2f373c24d84951b2d51fe24d848f18a551f624a8c3ea8f7369c24d8dd8a8f30564363831ea8c706ac38b9462a8ef17a4660547582ea13f25d4c541175151ce1118186824b1b143754121824a0484109547197ea151c5cf546f84420e9aa01c0e70c96500aa36c1bd08a614eaa35c55707c211caa34c7150f1e06d4294889910ae493a6b9c4971ae54e6e2ab939b287e00ba6e7cda9091e373a5c2cb851726125c6e74b85894212545c254678cae03a4245542f82c650baa32c843109d518e4208360a7a71c6c9e95461a8c22e142478b6ea8c3127424b8d96a8bf2dec2508dc6a847508c0ee545d87a61554a2dc44d08d11836306857b0c1d51660b186cd03ee20f418e545785920b1c3d49455910a12c2a29c05304d15146099821703b5513e38a8742a89b1f8c41e544ba846076aa24c5471899511e17392870d1a14e2a22c16d0661510e2ab943ea8830cc436b82e6a87f06dc0a181e8a87b056c0fb543b83de0d7aa1cc2c52595) (q (ReplayFast.packedGroup 6 0x1ec40e8877d0b7e49da131c04904c615c4364952b0d9216b402482630ae218ec2c286110cde0f841ed8013077a22243f984af09d210343d883ef07da361432784848f630f6c009858509d21034179863b009200c480895830f611b26024863b0c2219bc7e286c9110621cc3ee88fb815e5452364c0490962145c3ee457184763f32131c63b0b1a19bc0248031002e0ef4131823b0ae23f1447d8df684c71694308866f077a098c36487f484c7098c02487fb119a3eea6fbd5830fb91b2613180310c76161433783db0092004c1de8881095e13a420686c90f3e0fcc7e1901105e655e43d8c4d320251b260578fe684c700c42d286110cde0ef411f826300bf017c3fa4263847e18443fd88cd04c5017e056823f24ca4c9402f828e8c77184433783db0092012c0188013077a1ec4161863b1f3e3f347dd810b0b4a08fc056901f264a0a3c131805f0fe9098e02488bb2aa9017e1de88810f3e12c4257816101aa098c1f992cb1086017a31dc7b10586004c00b8031009601241f283db0c76184433783bd047616b43648253021604443fd88011bee3ed47d192650fea22c498393250d461a8432187170efa1b0c3eac8ad10860d7a3d8c04900961f54364811302163e92364c5ad0026005c018804b00920f941ed863b0cde094c40088b10d421a8c3be87ff251608ec30883bd0ff61fd44408585096212bc2748715081a37f447b86c909a63fa2364c6c9047602b4983879f0732190c0b080d504c60fcc3d887589bfb3fb480b80ad07e61e7a3eac013002e00c4025804907ca0f6c31d86110cde3e7c6fe8fcd1f763ef408585a5047e02b4415835b203e0a3c3ea928b2aab23dc3eec4d31f911f56085866f077a220c3ea85790f4a12bc942816101aa098c1f981d10fb9407e2c28611077a206440a88870f5a15e425784e907e6407a415c2d31056534a31dc63b258b4b1417782f11f3d4b167d282f31f7918ee175858d0b0a19bc1de82e705ca0d641ce863b1f3e3f347dd810b047e02b4a698fbf10320c8444387ad1f7212bc02e84e9203f10347e1463b8c4a188c2c2861104760bcc2d68dfb1f6a3e8c7d394d3064220547d085790b8256147d9452187c20f6c1f28049009600c400b801500263edc7e78e2d1c56148480f90310c761fec9c1955505d60bb48178ff5200a183c96285850c461894ac252c59c5638b423084630c964a1c37c860b0b0e172c1738669258918ee024804b1f6e042c7e790310a42407c1f08017002a4994440863b05d60bb47fa958908c61454258866d2afd56262c6957eab0f0d64a69463b809200c40258fb702163f3c818863b2af5561637c860aab0702bc08581d70a2e04f43e992671102112c2b984b09c5319dc33d835e8a43012481880af0092012c7db8fcf07b60f94018801700261484064863b83ae134c815460f8c12183c2c385c905ce0d9437c45218c2e16a4057823b1c520ef43e187cd0f96499c46288032ac2112c31786332aaa145c290865b0efe18ec98d902f0c1223ac2dc87f70ce61fba667c0af0c2e333aabfc2e706b255faac0c5cd081555fea698feeaafb1f5c3e447dd8f621f72abdd27d270555e6337810b03ae145c94284b111021f4a99fc10b1f8a3f2405781d70a2e12c444488830f9a21cc0618497088d23ee2d282eb05e23ef417383591f7608fc99f40f991ee1cf40eb85a50cde042c45d88c3118222043ec87cb116212bc09b88fb0d3e03e42b19276a4d316b430586e10d3e234c94592690ad555de3b38534aaeb10347d5482f910e20baab9c76d0cd555c6257800707f155be9509562aadb1c8429a55558b46094c12782ed04fa3fd48028fdf06425554ab5c58704ed55a62ce950d27ce093aab3c0af018955960d181930425558e331862eaac302bc30b8448aabf0bec173835929a63e8aaaec5bf083a01541fb4869896221a445a555b864209daaacc5c128a5555e2df841d0be954662129518a60b0bac1768ff52aaa0b9c7ef835904fa4c147f7555585d60b941909004aaa71f6c09d53058c32093c9829324a6274c4c9c154758dba51d2aa8c01d08c1553e01e80371f215536186839f073609f413d834d069e06643818e20aa9716bc02282529c5f38cc7218e4b1c7638bcaa4c2ed1d15551ea9d86eaaa8b16b433882512a870b44aa0d2ff0ff54ffe10d93feaa7f044c33d84b0aa7b3b4c4554e8b8b5e0114745553b90ae2392a9cc8b1118154de472953590ae0ea2a99c7890751015e11e80b100ae0042a98c51709613a962638ea4aa5f10ec0cd80a29c97392c719552d8f3e1f4aa94d52911ad54761ce839f2a39392e1618e4b0b5e16b4a7483031e9554ae40288ccaa53218c94455278b0e15fc3055521a52e4a3c3174d83808a360aa8ec68306060b8a725ce432a42547472555258e1a0d52725ce2f061a011475d823d1c9638fca938e5b05e654944665527873a0e7c34182ff05c55496337810b077a0c3411e83910ff6200c40088810fb222c425784b1250a04ec35086a30d8a056c38a8545035a085c3be86ef24ee238c029884b03ee1e7c0598528aa4713d41f4848aaa430e741cf8301286d547e15e86089b07360c12853afa75e061aa8ece43008a0c3413e951b849e360e6c18802aa33198c2f9526fa51649baa8bc61911ed545628b844aaa27075ca6a424d849a5446957862eaa1b) (ReplayFast.packedGroup 6 0xec2af855d078626347b492f51e2604242b083b707e6119401284bf0d023e0498c82f117ef554c43243f38b4e0edc77c86191caa00ec056855f0aba0f0c4c68f6925ea3c4c084823f17ee16142c684bf003e4c643d0870910b621947ab879f0fb60fcc09d82c90fe9263672a8eaf07e2263474181451df226347418f7d1e5a136c7a24f2d877a18642d493190f42219442f8359100a4a2c9c1863305d61cc41c783ab1e594a4634182e6931b3df409584a5131a2f047a284d909a63e043b987690ec2080410485611ee607a43a7873d189e522c943c66b0a412f0601d810b077a406c98c498d83ae3dcc4c684d51f0126360eb8f73039600ec085929103ae3dcc4c69287178126360eb8f7308ce3d14600898ca5230fc43b987610aba1584398855b08ce3d1433592890a1a143c43287db02761a6c6cb43f187e23eb626b8e8309aa3e042608f690216134c7a28043251221943ed813b18030bcc7574bfb892a2fc206bc0d301ae1e7a5e0c4d31e8926362af855d008616ac944886510c21f6c458813b0d46040c085866d097e3da21f8cf730aba4a441f78201041207a426e8f731f020fc44c4c73d1ef90fc6a3e8e831ee6157494883ef1caa51fc5e08f8103962fdc2b08c01131226345fd81431d5e0bbc01e8f1327b63da425485171ec2529c17385870b1a1194053801d0e123be47ab94d507e23eb2a53cf73252215741bc83eea8ff51f47418f730aba4a440a683eea8fb08047b9855d25220fbc104812b03d12f062ae8bc0a7b7157c2ae8ba8a783157c2ae8561080e10242c293bf803a1192948cf2d25221da43b0874f26d30e143588356a67f0114a8d531784f6527a948d2911e594ace9b486a2a5231da43b083090e9d0fbe1f785430a8e3002943c55d0ac2117422f8e550c22161400e8f7d0e123d5c1dc85a725224c62934c55f0aba36e42a08dbea4c30cdc171501f88621b2262bc55f0aba15042a38c56a0374c3409b4bf797ee1dcc3b0866aa02715842af94a716d2404624b8d909f8b12546d747bb8f8e1eea5fbcbf716ff2dfc2af85611b9a3f1424b8b889f8b15842af8dcd042208042478101013236727d6c7c70f492dfe108855f0402158424a84a1093636445bf809902013e963c6924e97ef157c3b9876117ee19ac5fe4bf78abe158424a8bf69c9308a43c787150a820e9c71ed3d90e81047608e84be9c370c841a64dfd8abe1574081810b0212393471e868d097d37de7268e3d17530f1497a4ba385720d5a40ac2f304a11ec6724935f1c711b2603384088cf31e0c38a93da8c77169ca90460f8cf21c5c1694579a69e159a2b8c07127811486a3f947d18710fbe5d48ba287db1e4c95943e5a82217ca131c1f9277d097e024804b002e005425283db07c21484337825f04c63e7c08583e505d64b142698fc903ae0fb4173868b07de3f1423084630a7207e492a92fb1602127461b43ef8092012c7cf84d30cde00c421f933e87db3f2425294991f76118c7e285170c4212c493088fa87cb01240258f9f00620f943ec928503ae1f721f2c0491f9a19bc46b88f90fb9098e12f852107da098c1f282f30b5a19bc1f08049006200549c1957b0ff6075c44084b10a2a118c2698ccf20350f9601883ed0a4216b413182f3047619bc02483bd119a23843fd8803100222043ec88b1096212bc94286a30d42056c0e881cd03ae1df438a86c50e8623c4479888d109613d429480af0f5a01640fb84d31c35098e1f685210b5a097c33783e10092012c018801504c64b141f242638092012c1318fa687cb0fbc1294263802a012c024825f07da14842d6866f07c20f6c1f280310032005c00983bf04c6093c1f7c7fb110212c428a84631f5a145c1f742639bf637e42b885990d16556c1318fa08ae316b433783bd0b0e15c42318fad05f616e42c3823b05ce0d6498b8fa28ae319bc28a84b11112206caaf8fb487db14842d6823b04be19bc1f083db07ca01240258031002e005400983bd0012044c08581111f4a0fb43e187fb1176094c12782eb1f4e15c42308463250e3ed430785870b72557c40a85790c323e8a307cdfb1bf2183c7d9827d2ab63e82307c6090c16192c37c45718b5a094c7d382eb049e3eb47da8dfb1bf2185cab388f70c5e032410c865b03b6183c3f48fb30756213c2f693ad1aad0fb600a804b0092097c08581131f4a001c29083e1002e4994403926711020fb41758fa71f6a557c2c3863b08c63eb430b85708c7719bc1ed83e50092012c00b8013094a145425684e9081a3eac2698fb129321cf4170926906220c847d98fa10b7e09f413443ed8cde16b4018804b0092042c129880111621a8c2698fb10e7a3ed212fc52107b60f94024804b0062005c308863b04be044c0858fa51f3e3eb41f687fb24ce15c647d83ef89a63ec21f6c5ad1bf637e42c6858504a60bac17382e51f4e0d941908fa1049e098e13e8fb30c16182433386f884bf148431d858d0c2219bc1ed8049009600c400b8013077a098c7cf8fad047616b405783ed0ff6094c17592c505ce0b947d3835906423e8c7d09325049e4c5c40c825f0f590fb62c28611077a22043fa879f095e13a41f9957484c7148431d80490062098c17883ed1bee3f121f6c5210b5a098c17882410c2219bc01883bd119a23843fd8803100222043fa87d9116212bc94286a30d42)))) (q (q (ReplayFast.packedGroup 6 0x220443385730a821a7c37186e5115621ec1fa847f115e13b444243f581a60fd20c0c60f0c423d8c6f58523001a00fc05985a1252e2184458885b1102219c2bb85730ada0edc3d787190a363c2c7a78415030218fc44284a909d613b406b85410d3e1b9445588af8aca07da3f2c7e5115d22162b9856d2ae10fd601f8543110906067858f4f033601d46f5856107ea0fdc276805908d62fac2b2942103013c2e2af8561203d1ebe01f85a1252e21943e6885b110215742b0953f09623c2c00481030f5e21d62358db08f5f066c0238f2105fa3cea310c60f0c2e3e142b9860f0a46003401f80b30b424a5c42d88810a2e12c4256815f0206001c93380af088e188442e87a310c222c443287cd0ada1ebc43a8f571c123d862d08423050217d27abc5a1252e21943e08f5702f2067470884230502022a7abc6e10abe144c235855d293a2fba43ac0af0aba01d4023819b1eae1b8c2358bef030a11dc3ef888b09e91ebe2b9860f0a46003401f80b30b424a5c42d88810a2e12c40819267015e111c43088b110ca1f343d78047033621d47abc6a105d63cee0a881cb110b125c06148758336157c3708513086211dc75047af8c1e148c00680b30a2e18842ae87af1c12108c2388d888f5f183c291800d007e02cc2d0929710b6220428b9267015e111c42e87a30ada10443d784950be11ebe05986e50dc615cc6f18f60801b131c0598f3b1e9a3cfc2cf866f1ed23d5c28b83bb11f621d43d788850fde00342584f698abe15842e085bf1d924d7c79b4f618c36187c455888f0a2e12b4258815f09ea3d7e1f4843c87e7075407a83f301853d5e30b8f489e8b0de40a8451f8a3e147498a4f13808e066477cc06501413abe2af85611dc24d7c7ad411d8abe157408e4e5582360b9a291c523098e3d92291c60f01663de472a84db1e82167c94b885d0f46148c370850b1e8211ac7118561083e17c4741c4951b09148e3078f5f01663de472a84db1e82167c94b885b10ce388c6f7855f0aba15847418f29033a144c757843108d63d4c23b8beb1b5e36c41fb815b0446060c291805928413abe30780b31ef2395426d8f410b3e4a5c42e87a31d06388c10882010ac2387c75785f308d604049744eaf85023aaa741c55f0822108c289819b1c3d395601f84db1e81388e2af85610b8216fc6f8ced526be3d4a307c4dd1cfe39e43078e869803168c94d4989875639c2439c7a30be1183e05780b30b3a185c3078e7b099a39d401f929710b6219442f92670f9a49ba307c617077623ec933885b2632136473a43058d06046c18282e68167183c7a28eaf0b5e395401f80b310e64a5a059c4d5016521ce4c48f731d0621943e688731df1262626e80b2913321943e680c890e739543078f45007e544a424d4d5282e0f423f1c8df0ff11eee24a8d9c8c1f136405943f38f7602221f8c05d0b8e0fda07cc66f25664a12059c0b31e8a3e041f88e5509b63a0c2618f6909a63dcc03a803b1df23df430c80f887e302cc7a28e2309a63dcc72a8211040208242b084db1d0607a40eb810101ee2c0c580848f07a62bfa135c7a510e65582059c0b3007e3952059cf810b564a5c43088b10c1e19bc13580b318021a82059c3f11f02183c2d5929704d604ac2528f6110ca1f341e384e7016604cc1f947c9844611f63c38567269e1bba1f9cef929aa3952059c53f07e219bc2d5929710b6220408584af0d8a056c43088b110ca1f6c9338df1250a1a8c10b87150efa1bbc0d688e311ba212c0fb87f725ae02cc23e861b089109ae3e48e831f02183c3378f610b564a5c42d8881100e219c1e384d71ee6146c77c86e107e205e42af82230f0e144c13583f324ed09ae2af83f102f21b8428984110f0e088c6f88561095e001c08781830fbe1f8c3d988e30dde1b0c36383f91eae4d7c76c829504d51f267418f810c1e19bc2d5929710c222c434f89892a29183e7b08f810b564a5c43088b110b64bfc43283f11be2157c2ae8f69078a4bd478987c90ce21f6c2d583b705e2216408486a30d42085c0d6860f05a60b442a2852702b2225444c883910921f44a3c805727bd3d867c085ab252e218445888650fb6157c2ae8f611ed20f1497a8f130ce213047b984c71d060bc4a90c8590a8e1a8a7b0cf810b564a5c42d88810cde12c40858e831ec2545626b8f72a6ff056c111878126fe159a7b0c3f11f0216ac94b8861116219bc42d8881095a12c40858f611ef93eb637085129ec316ac1e381790abe1cf434f82230dc21e1c93b851307e701d4a4e43f19d5e0fc47a28fad1ee654847b483f31ec2145c7be8617008a0f4442d92672a2a112aa90cfad1ee63df41f88f450abe15741e292f51e26131c741804302120f4443287db026e075c72a5515815e3952a2ac0670e111116029879e87e313647c084c31ed219bc1f98f6109a6136c1f88f731d0621d428b810b28a90fc62618f6909b23e041f98f611efa0fc43b487610aba134c2868f730e9e145c39e8445091e369a222c6170a2e1112a3fc55f0ac251faa53c7ab10c151fe033842d081151f607b847717013cb62c382e4931b042c09b43f3931a3da434083f30f93131c74146818abe15742b0845f08ba00942c684be87e73df472a803b1df202b42af855d078626347b492f51e2604241f98f4508ce3dcc0eb80c90f921f5c09b43f39caa) (q (ReplayFast.packedGroup 6 0x4db41e785e31a3517962b4856f0bc21794a5a4dd999d209426a3cecb18c30194aad4c51808204ea620cf0926be3b024c4c5c10b7e22ba47ec55f0ac23b449af8f5091f713542a18e22917f157c2b08e1526be381245ec569079d22be2af85611e3e4d7c76247b18abe15843d8488584fa0a0470243f98abe15841fc487b8abe1584364487589ba1f92435c7c110d521ce02992b68fcb00347184719847e1674a674621a80e060a220c62118c10036220800d1cc11106220800d01663a4426b8eab0e321f1626d8e9c8e331864056859d076e00fc2538eb9098e3a9c98c87a110b6219442f835911021f349458305019218cc74a85452a7d1956a0886548e131cf434f44cb89ba3aba253c3b72a2e4a3c98c44478c3222f2220c00d1d6903be26b8472801b00341e180b30abe15742d1803d094e132c7438709088203bc7b692f5099e3c5c7a484d1079e3e1443282ef100a3002220c55f0ac217042df844081df1c2401e87191c4e111c140847f10061efc07747198aba158411d85a30f8a1c64308845d0e1200f43f2824f10061ff43e588630f4653941e785f301da3d2432d83d31b291f9601e85a304fa3cc476e81991e264d2c07694e50f9a21941e783d31e911f1601e85a30f861fec127847f04fa389c7988edd03324d2c3d7c0ed29c91e9e01281508e330ef493287f5264a19ec33783591e2e0c147c2470988224f047ac841509b63d22340c05311f9132e26584a70c3202b401e80b30b461dcc3b095630cd622ec46192650f960a3ca72829301da262416044cb894e003426586808dc721943e694e48d0315742b0845d0b0a117c012801d002a02cc30c85a30d021e9c3ff46818c3200f42d1824f270611fc13e82eb2ac602b445d88c324ca1f2c14794d50526072c96e81511c0a066476244cb894e186401e80b30b46132ca6a87cd118a558a265c00d094e02cc2658619015a00f405985a30ee61d842ae866b0cc6558c45d88c324ca1f2c14794e5052603b4160838507563ca42a386218a86376230dc3ab0581132e30c803d0b4608ec26584e308ce186c30fc8bf1a8d186e79f8f4d1ed20ef4337956e894f003473480b30b4608ec2ae85610c361a0422f845d1de6007430885850e123bc42df83bd1dfa02cc3b987610abe157433586632ade36ec2538dc08c3700f477e80b309ae3bd430d85a308e6198c2a3856b118a2014127847f04fa38247748ebd07a63c4a30dc03d0b4615742b0861b10061ffc3e5928b0192029c23286112ac5186e9c182eb1dd20eac01e85a30abe1584127847f04fa382475e804703324d7c0328f1301360d5c778841101da1b842df80cb0f8a198c439460f833205422bbd4df049d15b608d81508a4711dc1f8451f91324a5a28ed47f1d41146e21188da895b4fac952447f8b464aa223dc5a3049d112e2d08d46888f157c2b0805500a611067ac935f1db903d60cc809a801b003426b80f487f317042df83f59d1a4d7c75043f3a82e0f3a07ac00d016639e407a84d31cea168401f8415079e216c93384772ac23a1a108c1a50a25075602980f7266503d600680b30ac2157c73b935f1cca3c2c6fd84d31cea03d426a8e8881eb167c029827f0066108c1e788650f8203be07b8088801b02cc2af820104121584307800d1cfe39e46f081e91d120eec057859f01de39d401f929710b6219442e880724ce1f043e687a30422075422585770c36187c1f98e7726be3c2c7328dfb00a6108c07a827f0f3e1954045826902ba1b8c37287e503050fce7448e7f1cea167c01f929710b6499c0578201041207a40ea8477088d0756108859f007e4a5c43088b110b6219c1dd8de10abe157428b851d1cf60f1497a8e6b048219c40ea86e30dca1fd430d84411156223c1f984ef09e6105402d83f687e7157c2b0854318a108462af85610b8216fc732935f1ced0756338869f0e7a3a1a077c0ef016506062a18c4c8223150c62040ef898639ec28b82110402157408881811cee51fc6fd8101084a03ba0c0c55d0ac2106423b8d9282230844100855d0ac210a421b8e771bf60404a3e400d89b60032077c0f716d50036291860f0166131c00683b70b4200fc08880ef1eba3d8c337929710b606043fa823b1d4506062af85610b8216fc766935f1e9d03be01f80b30b420edc263855f0ac202bc1f98ded1ede075421188ed01de216c432885d10ce201c93387c10f9a1e8c225844901ea14741fa81811ea24d7c76885c100a65564133949f0bea17cc363863d02b21b9428f41818b7e015423d818107f10fd61408ea687e700fc47d886f252d075605985a1098e386478592971ea2216c93395088223131c0888f5d0c2e3db20c0c5f501161b8c37294e3290903be01f85a1252e21943e680ee822315cc2b685230c1e003401f80b30b42157c2b0929710b622043108deb1ec6060470b842307ea54fc25684b10012001c088847f07e63b349af851a81df03bc06240f5807e075407a80c28a37084410080f708d6040421e8b6487e7108c42d8807007e09fcaac826707e60364a2c447f8aba158443a43f5884637ac01f85a1252e21743d1885b100e219c2b6855f0ac21c6428d83f52aba3d3c9af8ecd00a609fcaac8267293e17d499985f30d8e18f40ac86e501de03d498a43f5884637ac31f851b0e3200fc2d0929710c222c443287cd10b6) (ReplayFast.packedGroup 6 0x4d4a803c5ef0bd2279a7d6c06f08113e0610181fb03d13df631184649707127424d848f17053dce2e8840a9ed301ac1094f59893a123c5b94f57893a126c5bc4f4f8942362a79dc3a525ca239a790c22d01ba084a75ecec51e423af420c900a9e433c84762c4211d893c8675e90069e1b106c8ab4f098826107c91c4efd8b82099a778cef105de0bb487b4ef1a1aa0bcc8fa4ecd9d9a47e417990d69d9b0bbc17691049d8b109420d92249d7b107c20990149d5f0c3413e8f2a9cf31a1c1734e318ac2037c1094e238442060a70bc2430782176438e49798a86159a44dc97712f21662441c21b044a088456f45498a92226c44142f9858a0be2702c64f0b3137b605d852f08c537a63af87670e9d23be11888ef1bd2524a6f5c1ab0f0e08742a185671146227c45088df10821fa437892cb05e2076a6f4c55d2851379e11692fa9bc306b46f04de5843a076a6f0c21d03b936e63c381249a8f22a442b93849a37010417980f898c319c41684c418aba30f42a38da693bf0bcc1788e9491fb10549bd48fb8abe15742a18db8917f157c62348af8a822fd23d8c10b2a610bfe44084ae80b7136402d82ff1e911a3634186bc8cc3010493e825085ff177443a805b09b23a742d1817b0cc2543445c88050a2e01044538f1d05da1c1417f8f068cc3016c26c8e9d1e3a0a0438288af1c25016e346817b082a168428b85dd0f62016c38284dd0fca010c08583cf10ca1f6c18484d505fe19841ab8179034a4d1409b865d05020bb470546618756016a32ece3503ae3aaa02dce990bba3904006803b02f610542d083cf10be4a2c43287cd10b64994346810b1bce0ee41fc823b1e623ba438c8619015a1e84a7294d50ce619dc317828f0f3e06ac0e886610cba033c02d93148f6322fc022817b082a1ec245fce3502f610541fc85a10bba003401d83cf10ba1e8c2f9812b040208242b084d51d5607a40eb8495181d1a360bd84150b42131428b85dd1c9a003401d83cf10ca20147928705117e1a3475348ed91162372346c5dd001a00ec3468250917f1c142628ea705023864457c1a50b7d1a3617582ed0b2e3c3217fc2ff0b2d16fe18492628b2f0eac4c445178bba145c0068e388a2f16fc768817b0a2e3b2420a85970b420f3c42d868d1daa1354770866f02f60ee41fc8ebd0e323b72346c5171d92165c0bd84150b420f3c43287cd1c72075ca6a8ebc8a2f16fc76884d91dc219bc2cf84d31daa04ac0bd83b907f20804104855d0ac2177420c85171d9a3af471c81e9047e075c346845d0c2255bc76e468d8ee61d842b083d3250d145e2ae856108ee145c6c9948b1b6116fe2df84c31d9116fe2df84110b42165c1e78861116221943ed855f0aba0f1497a8ec10982131476a8ee105e219c4a9045bf82f6130c76485a10b2e10542618ec90abe15741e292f51d8216fc2628ee105e219c49a2936d0bcb05e47d645bf8abe157408581091da22ea47604597808a3a322b7c3ab069d05ee0bd83f489e303dc06144cb8756386a1fac55f0ac20fd20bdc5dd099616fc2f288bf006e0a042d1855f0ac2310412887fb1006200497f88810fb2218c45894c7027a3184457817b26be15bc47d859711fa1a342789545098a3aba346c55f13be23b42618f3689e34dbc27845978cf60b4425794890d9a52fa2b7c5610abe4d7c2f288bf27b60c8447e8597077a23b479b84d91d5e15bc35184b10a8a134c7a945bf821604242df88fd0d1a23ea630cecb0782179445f8281006e168c12887fd0f462004458880310c6157ca6388af02f2318420885130dc21c14757856f0d4131861fc855f079e17d476486e10852144a620c5e5117e0bac17982ed1d5e22bc47d870527b623f41de83ab13123104401886311da13647644c418bca22fc23fc03708fd2626190834e917b49ec62847b18b4652aa2f2c7b11e163b2c75085a300ca17740068f591de202b430c9563117623149328805051e300414982ed04e223ec19088ae8b7f157c2ae8103021612fc47e456f8abe1574337867111fa4bd447d4569891e32ca265c00d0f610fe62ee85b90b8216fc2b78569117e51542f287e507f222f447d82ef099522f62dc85c10b7e15a445f88af28aa351a2f2c5c10b7e15a445f856f0b723b2c1fc82ed11f6318445745698ad217947b4803908460fe414094a9117923ee2af8561188117962ee86e50b7e17042f284d91d5d17962b782f307f115be2df85c10b7217744c485e51ed2346c76585bd117e15bc372c4db0fc916f60d2843700923be22b7c5bf0b8223ec75785e51ed237842de85bb0ad215bc01a83f9107a1fec401880111021f6445886e5098623f2372c10b095e04ec25886a10d46056c372871527a9346e2af85610852101a47dc5e509b23da241ec28104a1179668d80430b7e17042de85690ade157c2b085e51d5e107c1e7885b10ca22043ed8de526be3c2c45f883d1d824f6c47e810b096223ec09e4de59a36010c2b489890b7e17042f28eaf083e0f3c42d92ff0b7a15bc2dc8ecb1bca4ce445f883d1e121a0c17f82e5003e09da41ec043079e216c44092ff02124d14168817b063e20f4262888f11fa13d42574de586220c84784810905a1179668d80430bca0fe26f0c55f0ac237a49af8de48bcb15a42b785e49a3716fc2e085690ade17743f283f909ba011475785e58bca))) (q (ReplayFast.packedGroup 6 0x59ae0de8c76acd32cec2478b36accf125c6ac5665aa761bb2b31d53b2a7d59864219490acbf4af4a3a565d80ba09a2960c77d2581596e2a39280a4af495c9ef5659883e1684a5656578d361df411283a72a760492b2ac221042e2bf2b23c1332c8d594e8028417240d59467ac8b64ab9b0dd4ae6564f8d8e5562b26c4a11ad5592e2478b86ac930ffc03952c78c3249e2557c7670ebe4b1a549ca93155d591e162944a8de300f43784bdf89362f7aaa6c7750ee61db419c82132b6e5532a04c547281156de3ba8773023e56dab22c58b0b221962b21c5431ad159069d98c049b3f52246cf563f8ba2103ab1ec4b90a7958ee85682f1226958e634182e4ac6f037c24350d985de4362b1ac4951b6955663c49558a57700dc95d555f8f12557ab19c0372572092ab18cdc90a8e312a69dc6c50d8e34eab17c229043a088c5cd562d9a0a150467f562b8ba2101ab12c57b2c4934ae0ad81591a5558a60ad95e8ac4f35ac24a8d64ac4b15f432c4a93891e2a4ab11c6b91bd158862d39332ac3f0dac1c7561d8c46118294dd29b162d2c662478b18ac37048c1b182e0ac330b14a17561782c65082b0ac2c325952a161228a852afe2982b09c54b0a69495e92b94a29a17150468555e18d361e1caf054218a8606b494051318a8e44c4a1054f38d8a056ca7986ee97bf12545ef56118bba1bbaaf5c54f2bd5583e2aa8de8aa8b05643639544ac1b54ec9c2560b8a7e139aa26d44d2911582612b9488a89b5134a3956078b921822b02c0210815580eab7841b1de1580610d83a8abcf0cf4af355ff8b0e163432c559b8266085c1d4885110aa1f843f5959aabab056436395d4abfb52bc42655fb866a0ccc0b892dcabf31e0409995f78a8e57caacbd5970f69551ea37869b2a8d57c63be821d2be14df69be8566896f12dc2268534abeb090c1228332abe7085c2b388a311421f843f4959bab36060aaf8c5470d365786af08566abdf1724303544ba92206aca2555ed806e4ae423f4e058ca63812af5c4b721a949d693a8e22abd308840998620abcf0b645a14751a2ae105c8a746f18b52093a376c6f10ea21bb2af2c6c50ddd1ea616f868e82cb05943d455e3843a2bf2af0c8a31142237c46386eb0ea64ca280fc159203d4aae95594728fdb1c540d687410fda076aa27c15b1a054e2e9c5944eabbf155c23955dd80ea3d7aa04d4092945573e34d95ceabaf575c28955db82161982aecc4c309f93c267849231083248a2aebc4b328e95756a7986eaaba7125c66e55d1804a007c07555cb82ea0ce2970cecd1de21074ab75131a5c2159a766cecd2262572c8b5486b80aa532c4358088aadf07acab755cf8e7e1d4c37555cd85d20c3aae5c2f105e644ca1c0c37307020b9a41fc3970d9a20fca4455c9a556061aae3c15921ad13d636284f4a2633b348554ef19de244c2ae2d35f0879570e41c831eab8310f4282935eab7f108c20e9148ab7b011494b55bb8f06340aadcc2210266501c0c255b78246084aadac4b30a2556ce08584aeab63061c93a86eaab5f05d419b55ad884240b2ad5c04504a156a600f809cab4f40b49178417246d569685982ef2185568e091954c9127224c42755a18aae31daacec03d2b3a5392acfc03d018e5676a68824eaa5b1c34a9652c58e1a18320f5d2c51f6e0bb47fa41898082093a0c2c18903d60612acdc1ed03b556661798e8aab2f20e486b55958dc218327b9d57b00e2195c7b955939a26125c5a055918e1e144aac7c513098213f2ac6c7891a05562e29f8472ab132c7424a8b18991f1254647558580da09daac1d13908423efa681c2211a05456e178909ea263456c85282f1226156066368baf0266302a2a8c5510e9d55fe0e3836aaaf701c496e4d71891e35c2abcc3092aeb1c141ab55718d3636a2ab7d2c51f9d558e24b8d70aabf0884aacc3a92a761bbaaaac15b02b234eaaa9d019205e1054807554f80de13ec206554d86c60b9aaa2c7e11072237c86b818305e21baaa9fc77d0d361baaa98c015003a0282a96c7050b6d54ae03280630671544e89c95131f7d5486178910aaa331c543fb5515a51e0f42a89c417227554362619474aa13046c1724117822e0542913c41d0846489aa71c121097d032e36386ee818f032c00080c6a9bf10cc0339580a5e34bc446d47e38fc61bba464c8df1191533ea96813ca98f19c408482d2a97f0f941e754b582123182a55c8dd0dd509362d4824ca95300f4abd5313807a4c4a9c3c623270d49e62d392789e77089479d5487807a55a2384c5a50e1151f60219296a8db1674a8c545585de5512a14c59d2ac53b3e0208ecea8430874a43490185e224027a7c49d1e9d25e610e89789bc3150c6f0483d8b4620f2a0bc03d049d23f62d088fc87db0e741f6430b86165532a08c03f252d4f562ce950c9da70e6476953a58aaa4e929e5c21f07494b561cc92d4a7731e1c938536f84fe55629b6c0452a9d4d162a9946ca633086c1d352f58aa24ee295bc55327954ace1db9318919b08ec46652a981be4c3a76cc5171db1146e2d0851aa537125c6535287815a1864147527d88a2038c243526f80ce10c499852258b92172c3bc4e638b66398a6cac54f1b29435e363831c9b2b12cc86a4b8197022dac24b8d9297072e0c6ca50d5837a14e25c0c49d091e2e0280fc08528e5402e3b687670d1e) (q (ReplayFast.packedGroup 6 0x19aabb5c8bb25295da6329840109150d2e1a582c0ac270704017445388a6584abb3c64b2c0d5cb6b968598aecb1214243876d2ec7082c27e453d840a14f2a0fc485090e1d9ca0f4ccf999e4e0a677c1c719dd1c9639287290b315d86325926aaebf037c245575d8eda120427e575b8562515a43ec0ad051d21c643e8870aeb31e5c33557578c965c62baac067085a0282b37c049085a59baba9c04703360272ba8c2f310795d3e34a87f4a997219ca6540b5a4ca02d414881af0f3d19ee33d82d0ae9b161c1715597900a11fa082c107020a0424acb5651aca2125c6c2574b873e1b4c3bc5749843e01fc93b440b80e2102aba3c5fd0bee1662869d74705e60bbc86955bf89b607a28e4d1c9239a10747f140f983ae03e23a8d7492b7e1d42587cb0f01022eaa5decbbd00fe2cda205c5d908155d267e58fc1082a3f0a570c08501062b82ba3d0a305e244baba2c5850afa182aba1c68705c5380e2d68e0298ab302c03f8b9c8d130fac62a46858d121a143bc574188764f1a9cbc5cf04ed21fe5ee8b6500fe326233fc87f10bd19f633f867d0ef112de39284b6905f19c40898c61105e12ba45ac6030cd522ce06c939690d31e3c11483a910a2237c36286ef02b65ce42f486c50f1e08a41c984950cbe4b441d48851109a1f8444687f71c4613d4a4286770a32042c02a88688da3214444684f5092e540c45988b48d9f1b443678598ae7f0d149e746fdaace1bf4ab0573d90a24e12b9dc07f2e7351cc9cfd39f270913d60ad84f4ae6f4e7c9d557338bf65ccaa9bc7872a6e36e2b9ac45909195cce300871cae631e443a7572fa0660bc4823515ba2b6446ab96c02708c55cae2ea8778ae5348943025653aca6483ab93c5e918e95c9612182aca7c34f8419c5717ae2e3292035c06b08115c8e11283a8a9a35344a6a48278732191441382a2a4f705ac0d34135a4f604d2b90c2252cc95c7e1129558ae3b5c4c242571b8c7a1fdab02c58b2c095c5eb8b8c6cae33027c030806709155c5e64e8ca3162a595c6455715880e5c4e206806b24d559be033809e96a7189422e431d90a2213441c88412cde0c725a6c6b10e1d24fe390893f070a2d7249fc93f07460b024a0c5fd0bee1c7249fc721128224fc3b3875b0cd60e8c3918b530e221d943a38389071a2cfc583821b03560e94426884106be0b0c1628b4d2e261c742d9847316ed5c4e2fb85cf06720cccb88c16b06ad04fe1ab83348273016c0594003827e000c09c4ec3847609ec0298ec3049547b6085810923d95b063c587811b015a2eb4592030826482a68dc5ad1a3559562d796c0abd7087cb2a483d806e20f2af3c6d72bcd56be39295eaaaf71b74ad754578bb255ea9a2c72926894c1601e9304a7df0ef4a2b53d787424fba0aac15902a93dcea1993d68ba7174c7b9570f8a723df2b86c5eb0bde5c2e6d18543187d5c263c38566ae0f4a3c1e446e38dc60f3ab82c03d04fa5372b81d19504fa451a0c0c1811b855c068c7921704fa4502b7fc017003e0282b7ec5c90b661822b7dc2872df3203c42856f78936123c6d956f58032008405056f3892a2a82b78c187273e0e92b77c0652d795bb63b3876d09fa080c29c53f78b5e4fda061c1d7027a002406156eba46209f48cd56e9a14642dc13e90ecadcf4174825827d210d5b4e924916704fa46a27eccfd9234b5b4c140827b23495b962e98272829f053c026531fa63e32b2b71c6170c3246f2b70c5a3083a015495c56dfa28a400c13d9192ad9b0424989531f892a329a8d5d309263e4a1a7eecfdd235645a413d902c9fbb5b347e6827d1fb95b3614096ccadbb326c24a8ca0adb702140c3502797be2f927c9cf93082a3e6276fc423082e48e2741ce831b1502de05b8ede9fb33f647e4827d204d418e829827b20c55b6613d9194a647017499156d79f1609f47cc56d5a0a609fc82156d3a2c609fc88956d1815a075c06156cf84da0d52b66d11704fe45a268ad54b1a2a520ab65c8b1102d5b262d1924cad8f5b147df96b9ad724002b62d6c3221a09fc8a156c3850209ec8c856c18b4e16848b456bf8b4616a42d7922ead7b174c96e56bb8ba60a9c96e56b984fa3f4ab5bc5c104fa3b6ab5ad4b522f55a7613d969cad6719c435156b1a29e443c13f8fc09fa33fac13e8fd0ad5f22c4b56c66f0d4521be4378448ad3709ecb4d56ab8bd65992b54ca912d4f126c55a56a586aa0becae544918922329ab51c5ef0bda371ab50d0ed08423eca8bcd17904fe0a048845179a24e09ec8bc567facfe3f8c20f8feaacff1094b3f569f8cc6449ab4ec05325715a6e02985a9257300dc95c8250a5bf120496f569980864bcaa6ec0ad29b95a5e0208fa8ad2b16bcace53ed8c3202b49f680c4ad27169c97b56919ad6126c6ab568f83564ffab46c14926815766aec8512ad17107c20c91fcad1316a4ace56658f1259941d456878d8a5562b42c5a90d015a0e110821b173935c60d685431bc935666b88d591abd35c624d8d70ad03168cace54ad8b5e52b2696cd2d092a34a2846c417211959fe21091cc9ab312546ac48c991921992b3ec78d0cc959ee2268486acf31e3433288cf275559de0fd820b020113be36284eeaceb12d428956738e2a06b42a28526ab6f56dc1744ba78442086c5d3563d838258f2b1ad6351b8d59c686b966f83da0d7ab36c54d0e9d) (ReplayFast.packedGroup 6 0x153cbc156d5865209da831d6d50502418abc6c92d28ea24f28fbd16705da47da498c2af12612a264ce9475136129f62a18ad29367151c2a089b292630accbc58a7d15121264498578b8cae0f041e180e909195e261e083c30c961232bc3c12b0c415e163258484af0706f4a19578185aa0982bbfd46525954d9e369833326ce57ea4e8c1ab043a1e1c4bc88a3113e228446f88410fd24b2c0ed82f1024927364e889cd1902325c5e28c08aef3005c00a81e1039119fe33f84a2ae7f595419b56bfa766302ab2fcc0d276632c2b2ac5d50dba2a3ab1fc34126a158f60e180bcac2f125464d4b4d8f222d32afec0bb08c9434e29884e693e3434c4f855cb869a4a4419c55c982b251caac2d3b315e955f62a192d0a9db15f4a765507892e32ca357d6bf2caa45442ce914e8d4f1a9c357859881c30e8407080bb042553fe01f83cea8334acc01f9418a9f31b4c19c452b8a56156aa77d63d0ab5183e183860ea9d319c416954df807e16842e094bea9b34bfc6305455892e2fe2a08c15b2b9213d2955c15b255613d2a03c64b2c7d4cce0b59584a6471b74ae546558846195428d49f193e2454a951d4ff29a549d61fd975ea02708cc93d4f79803a005404f4f778c4a14b42314b538a5a2d4a7b2c889095d3d4e26991f69e970bcc9894f47839a03ea7a0c6d32e7d3cf6325840309153ca6b2f928c9e37219494b4f0fa5fe08f433881090fea1e7c1328c608dab157c36a4f058d0e0ba277ac66f021653620e0c1c1097214da775c2a525b93b561b182e89d5716bca084e9b872e05643e84bfb97f62faa73fc783035a15149ff4e738dae0cdc19c82d906ad39463c396169c8709fc3774df187f658da6f7c0530b42108c99943158b520c52667c5850b1a0b9cafd497192e225bc0174cc38d8a52bc46e95e48cf7061411094068227044c33d4c698226515250ec76d2dde0cda4f8d0d323e60bb487743f3883e0fca4e2c5af0b46480a4c9c5a70b4216ac92643f387e6031a18ac03d199d0c2e2c2857d0c0d0b3e2c585830c0d09863698334824f16cc2e6842b0c15017e3c4815b24ea5792007c39b061a08f474d800f05d60e1c1c48eeb1c863d1ca7c803d0c324e0c98387fb10060a5c93292ff05220b3c7a5805f1e360c1c739810918c20c5413082570f5a264c4e889f103a20e9439c95fc80bf0b3c7a58e9b1c86003c1758f4727061fec2d48eeb0c3200f4a7c830d047a0e741cf8f05024e37bc79e83bd0cde3b0c02f42cf801e0c2478d400f801e37c474d8eeb1c863d1ca6992650ff64e0c37882ed05de39cc7a5830b1e35003e6f88e9b073a0e6c721803d001e0bb41778e731e963c6c1858eeb1e8e16a437888030ffe1f2c94582cf071e1cc429442cf9dd63a6c01e81cb29a9003e007830d1d3608f47758e431e8e53e49c193070ff60b3c1308257138a1e7a167ce9b1c863d1c9c187fb1dd64c1ca7c830d047a0e7c50e879f04b231a2007c3a1073e0c3474d8df1047a003c16582cf19863bac7218f47051a16a49c187fb0fea096c6344e1f84fa3b3a6f8ce9b073a0e7c1cd8f0529d2049c725943705c63cf401e8e730cda2384179817929de380a6f7c103073a0e7c09382e106023cf40858e7296ff16a4a8886f0912b17042f946d18e024e8a319c49d10a2237c44687e109421e1c27a815b2bca36e4b9d94730b3e015436845298c3218ca05ac0b51d55145e9f594d4895708fc056879e895355f409d415f847a4c8a08ac55f0ac210acb0940c988762e0a05ace51007a02d470f8def0a2e10ec728803d01923d0408a80ed1ca23ddc95988650f9a539477a41159e82158479484732ca1032605a8e1f1ca200f46f785171cc611bc05a8e1f1ca200f46f78517087201242b094df1ea60ee411d855d087e3bd47bb80ad0b5218646f893830956196c94a88bb118649943e58291018a032407681ab2026027c5c0804f0e361e7c2948f0f058e057c2548115112912ae77a8f770c3216a472880ad016a387c01e8def0a2e16cc21c856129be3d4c1dc823b0abe15743048b830b0a161c2dc85cf01da119476a80c5004a54c402e87c3097e2dfc3cf87f509563d926f8c0ad0ac2200c3ff87cb2516031494a80ed0cb62e0a6f7ce511eee1bc43ff928b1dea18642d4862f0942567205ace511cfe3de42d680b51dea1f5607b959c816b3bd405697790b5a37c401e823b1bde157c2b0827b1daa4d7c7a983b901ee4a8c0628f770f8618649f69507264246ac05a87f50e721ccc9c182c70c86170c3ea577ba832236a73fce7f1be3157c2b0805300aa37c273fce511dea02b4bbd8f41099a3d941de92a31e1e39fa951c03d04761e943e392a2aef700f42d7977b2efb236c43287cd25455dee208855f0ac2108c20b80b32c263d4a794c561083e104c21080b31ea6537c70f4e7f89ca39fa437c86f290537662d68dd92d593c3e08581091e1d145e059828104fa3ca470f81390a2e3de4bbc977b05e6380c2f78d150b7a3d02bbdc00d1ca15de6338866f1e1f3c3c9ed8f64aeef19bc2585775976630540998c74ace30b1436387172ce22374a9f5671906a2104b3846b38a8e08749c446a98d661aa42cc4f8d9f1a3e741778f88ac27173420341c5838a584abb9c4b30a6d4f663a093d92a655d8ebb1848aaee31c942cc84570a7554d6a9a88f4aedf1734547576d8b62))))) (q (q (q (ReplayFast.packedGroup 6 0x49229ac3bf07864b4429f846915250ed650a8aa72f1614d20f8c5930b0201f435e8a3903e2143451283b513ea5e2c2478a2c876b14345128929120a1df4bd483b51332151c10e848f0ace28b444f87f70c7a243a1dac3bf078a05142738557145107c603e83b5126227d44ae892914721df448597a904462454518815b2f3e253451985412842159c45188a50fc2223446f81f0929b5ea41e183c519de5e0c51089990356596a494c3c3078a1c5c4ce4915920a1df4bd483c107860f14a3a84ff143e289424e8929122a25343fb94af133b1c545108cef146525361e0863d0c8a28dc9548a2c922b1f7c46e95c9084a1bba482c3c1078a1b1436397a4876b01f46a3890483e31df41da86c502b636e49bf94852bca22aca3986990d2607c2487d78f146d24169ae8541276628ccbc18998911751bc42a88a5111626ecbc1940f15a1222e01683bf00360f140e5959b02a2582a405c15b1c4519ce2c985810b1e16241e083c50d8a1b1c44d947512c118fe2c085890c150a6e71e931883675e3c54b407d80fa06cc14d850d15550a6e0d9826787820f0c247849d04ce2b0a0d9c07d03660a6c28689d50c7e1274490463f93aa5e542acc48f13b50a6ebc1829b15a215041bf92d114f114d62478ac0853701f42c085890536104430583bf078214d40d28ebc8a6b0efc1e0968a853714d4114829a8a6b01f428185350a1a2a6229ad78300fa1e04362850d153a15042b388a31152237c42b86ef0bd62a9415d938514f106ce03e81b30a6a14344d44535893626dc247978f135911161df83c11d7a25b214dc37f14f1099eb1b894c83eb17acaf2407d8ab201f40d9c5470f0208742b388a910ae0df498c8a7883630f041e2978c827b1284564407d935600b40118029077e006c1e2807d12a20534273855712e101f64d583bf078a01f44dd814d09ce155c55c407d844615643c089ab077e0f041e183c500fa1f7c3f0888b1146159c29f84e7029a2a244d98cef286614d4a0f89a104061d944d694af09fa11e427a89b080fb15644d582eb077e0f041e2807d28ea04f40a684e70a7e155c2a781b10d8a2ac20d8c3c1078a51d448a87810446159c45188df0dd61a6434986ef111a0ed40d881b328e6060c0f89485156107c601a85bb02164a143e9886711021fd4257863f2aba13d20d9c15b156106c63c082230ace228c46f86ef0dd6227c448888d114a06cc13381b1030e07d40ad81f084cf088c3c08567113e060c9bf81f503e3546456241b3a90a2b1438a939103e222aa0d8c0350d26228c44688a5076a0efc1e1810b250a1f4c3eb886711022184bbb84af0a361c5427a88ab00aa557479c84430f3d04f61118781077e0f041e28a891362056ca39818300ea04ac27385130a7e159c45188df29361bba03ec2230f020efc1e2813d09ce14fc2b388a311be01f4ae481b1133904f6095814d030605644ce407d84461e0417583b5077e0f1441c807d027a06cc0ac86c72b8e032ca3c81830dd60904084859f04fe1704029812b006a4a1427387d30a7e201c97f87f50ace3bf414d889f0c8252ba0d9c3bf078a26740a684e70363155c525413d8ce61a4c375407d9072223411182eb077e0f041e2948500fa060c0ac899d14a2053427f90eb21e2105c523407d84461e041da83bf078a04ac01a84e70a7e159c44f88a904ce041c09e87d325fe06c452a81b503660a6c4878a510f3e13fc03e8a4685371b1cae394e90dd506c61da83c3078a33bc2a789a1120a26740d8844528f1099e448853f006a0f0c1e2939114aa33bc2a789a115122674a5786ef2b8e3a6ca3c829b0b760424028827f04ce04f43ec880a94ab0efc1e083c5158a295427f80cb153a107421192228ab329f42ac83c3078a54f40d681ab15a633bc535553d931e088c56e878714fa14fc2b388a910ae227c4c78a5f04462aec50c938512612aee1cc87b3019e0364bdb4a5f87820f140ad815914bd29f61df83c314f926ae1df83c31356135453ec46b157529963638a5e93570efc1e1838709aa299449893b308d626aa532c38709aa0f0c1e2953d0a6a29f45328a792c5e4d744548857074d27e61e083c513f251d45054a658d222992a9ec6910e2254f4a198a7d2f712a261e083c50d8a1b1c544553d8ece1c443b2878107820f0c1e281a90406081427e848d2f76151c4a889bb132e26c44d682230732056c362953caf771c4434897b8aa7b1914a9e4a6587860f14bdc87110e2e1c5429a836d14c957561e083c529ea5754562947514a95ee6359938904462542bdbc94d2f2a2b0abdac48512e95ece1e083c3092a58dc54b57b18aaa25c29fed45127fa51ba2acd7b10aae156455d57b1935615544df4cc7998e5c8abd7c21b035a076abd6c7150f061d02bd5c21928955ea61c98399126227d2a32d46529215e9e1048778af4b287ca3a8a30ab5716bcad548298b5619c44148112ad5f1b4c19948c1ad5e2302bb5d2652ed55e8e2d7933eaf430b941888268af3f033c06c89292f2a28b2bcec0370b52544412751318f0244c24f0c9e107d6276abcdc2bd1549532ea65885aaf33169c317928f11b54bc6978808aaf2f08849d5565d8b8e597252fca5f28ea2b3abcac3c1078658dabc9c3bf07865e462aa846894f30efc1e1846d14f15e3e1e083c32f0929f64d98a7d137d24c61588930af07) (ReplayFast.packedGroup 6 0x24b62a3878111ea091498c88550fd624b4095830f0d225eb43a08a0d0e2e27ec1e2c1c7078924b62a3821d26b635c46f289fb141a06a41e249298d221ac417c8a1313ee36e49918a08924b1c843af8495140e2486226942492370874960490b80362504988490585ba0daa476c7870195227627b85708ea30e249d883568dff579447684f48deb1bd437f87788e5715c4b2a93ce8b2717042d1827d0be9163e17988cd008204d22c4c0430216406c1e745818092027a2bcc7831c7a493a2acc01b0e4e1cacba345358b8e057a249c0f71265111613d979c878b0914396836a8787086c10c892e8783151c3a143bf82ea1b74ac741b384425cdc71141b18b560f3a014c50f0141006e014849b003500a600d80290a165ecc2bc4023883a47f200dc1b3088a0f141e181b1003613fc011893114f20afc496850d127a249448d816304ae5132011c4ff00460adc2868229270a21443f08839077e29449e28960877f164c2c0858f0b124fc444d960912b1008e0148603077e0f04286933d0879006e0d881b3088a0f1401183c3003615643a8849307824aa429a47518782291c49a92a9056e2a5c50080d90c8a095c151881d109a22722acca790ab20afc49a455994f224c4011858904ee00a41df801b07820afc496809f124a253412b870d1fae3f6c20a8fd48363156455281b3036225122acc3c314b211141e284ff0a1a2b244c186cd02c651cc3ef87e1106a214418f82571422227449841b3920a06cc1e2801b004603b4249c09f00520efc1e08ebd0e1a2522222c9eb088a248448289d509265e3c4ed44458052142c4ea83c1255215621e2c0290a1e00a428583c5088a0af44944445878a5e6c014870d077e0f0476243c5926e25544a8896c878700a41e1833f068629e448583c1078a51d448287050e1a11141108751159227ac552815b010a5bc23a8c01b004602841df83c10ea23af45124751857a29e411083bf0782257442887e1126e061c0c2815b15321d441799552926f24dc49a807f13a9257653c8221074924de0428081124111161e180290036242c011890501421c3422243c3921600a41e1850b125327ac4c180230b020efc2c4801b07822a940508609010a24547fb43c392160af401489290ce64d84bc5933d07820f14a3a8905126e0f0c4a6808512a3020c48d494d877e0f044a4cff708263fe21e1c3c312d924a699e83c1078a51d42c985810b1e16241059789120a24dc1e1889b123625d44b6808312510f0e1e1808500fe24d21e1c3bf07820f0c7fb8ff91ff6104c23b8a96926f4cf41e08955124227544f080811ff106c61e083c3036124a61f58ff8922b3fe420a9000921f105c211920a836358dc0d8490b8a1e00a2482c50b0051222e21191d48ce71b4c19b463f8f02159a292c03925e101f62f59558805300a403e9793157107c60998d70805300a427f83c100520f0c1e2976503e201f2014c02900fa5e4c55840298a4a01f4014849d2f2624da014c525005214342bcc9350367125c25081b28a4b01f401483c107861434b1b81f1af262a4a0d8c48f09362afa09ec54313a100b63c38978805304f40d8802d004600a41df801b078611a44b841b1827a01f401680230052006cbd8413d82b61b1409e8a7904421e241df83c50752188442888550256237c45286eb0d22139c29f935c827b0e1403ec07d0b26160435e813d15ba07c42bc86730a7e28fc4c781b1159e18fc1d1893114320e6452f87870446159c451889f0fc2223455d8183290a04cc4df978315a60aec292971b15b119ce4c783a3126200b41df801b078a139c0958151057619ca0d8c4ff036119cebc18ad314be19cc3ef8223030519ce50c8ad90c7a1e1431f83990fee1c6c1bc8a6a8c7f0f041e286c514c915e609e807d15ba07c44c78a5f0b26160435e83bf078a29e43c48221076a5e1c27343b58a7e4b42133d09f218a0bbc86741f1827a14340d8c267155504f603e81f1027a14342c985810d7a06c434d83b50af2125c250849d036706cc5524579877e0f0431f8934876b0efc1e083c32c6e11b454941b1827a143455383c10786127424789492c6e2b0209ec3b503e204f44c386732a7e23743be839907820f0caf889512f0625f438a87f70c6e1914bda413d80fa07c42c985810d7a0efc1e083c51116241453c890b0efa1a6c11185792f0604f4273812b2baa53d42a08567246a48b445187e111be061437694cb0a3504f615d82230d361df41e083c50a7e159c45188df2a8a36e415c81b1027a51d42508a588af31df401683bf00360f140a88a8909ce54fc29f857892170e0c4dd4905911601f40f885930b021af4482890b13752416a37885111be1e0c34d81251229222eafc81f0876b0ed40f885930b0201f435e8905130e285449887831115242ebc18ad10a824b42482c3b503e2164c2c0807d0d7a1df434d890b121e5e2c48285930b02163c2c48915113613fc29a49158d361df41df83c107860f14aa382210d7e1d4c9ec853f09ce04ac310815309fa11c4558490f8efa2564aa386c50d8e27e2485c69b0efa0efc1e2893112b2242c27f8a0b044657c4a7a8997025628142ab84e6921724c45008a790576126c50843b583e2164c2c0807d0d7a0efc1e085030a1a0ed434d890b1262280431fc63f1e11242e34d877d0a6a5e2c5058905ac1a)) (q (ReplayFast.packedGroup 6 0x2b416449fb848a090c19e935093f324ac24b8a4c93ef140c36f49d183b20a4c12282430b1627424fac24313e745e47e88fba93d72b34add8a8093c3298c4b18a6113bb056cb9c49db87560d324eaca4d092a295a4e8c3312bf6080c3b2836a9383155c9d049bfa6460d524ddd17104fa470a4dbd05b04fa41f24d9c2072f4d26c6122824329f125f610e897c935b087489849ab8e4259b24d4cf592ca12686b6196b8933b1e24b144905837e24124ccc33f2f01265e0738f3c932b048c76a43418682404a4c7c78f2d8112de2a584b681cb006c14981d901c9030e01d80c2930f1df4ae7498384824fba4bec78128111fb62a287ec82ab09040aa49758a963dca4b6c03d29b9258614095ec90d71074435495d872e51624acc2812dc1255e10b92c092ab039cb2449518f06493a164c249048e0b24163815e929b1254556494981be49aa4a2c245048605640ad89c726462772412c15b28551d662508a56862f209441181f7062e1d6249cd38525ca0a8a49ac6431e751fe653081ab13450a6614c87f892630bbc76b47f38fe624ba496c7110e2a1c5c54249298f065c8c98c891c91e3297449488f1133524a64cd8a4111d60f145294925806e3b0a491c2970fed242614a87b2919f08a411189669197095c2f593b8916b247c25089e684cb090c1d596c683b30764159826490a71e5c45a481b8f2619aa3f9c49714f509963f981d904ca206c0ec82651286125c55e481b8942125449c47f3856207623d6d193243a1b9e13e91448d9759f44678fa48d3311bc269846c8ccb08949d5462ba00e17b456a46298106021448c461dab7e11ca283c24305f3418cb6b8f88857f090c14dd05b209209ec7c7426581d2195cb9241d9857e27f414d8995043607645018265142e0dec3c9838913f627cc0d583a510a2215442688331072237c3f588410aaa0be4283874f0e221c841af8a0d05e20bb42a191668a0f0afc4fe878f138227cc12282430d221ac45098db914124c8c4fb834f058a1b1ca52912d04fa1ba217cc245048635c4506872112521d3a132c1d90536265432d82bf13fa1cc4132837513f6151c38b81ab0f06086c98c968f27ba21344278841118e0d84949976b250d099650b8995057e099214dc2f912460a6c29f8a03093a4e844ff42f9857a076214dc37913f607641c68387142e27cc14d82bd12450a6e38b82bf13fa0894373884f118e4ca45098797093a125c4ff8a070c064b3a0ecc1d905360e344ca429b857e27f410d8a0f0f1a0ea442a88a50ace14fc2a18a03141a0a6c0ec87210e9e249450741d9857e285c17c899503b209964f98265141a0f141c74265857e27f410d86e7109e231c42a87eb10a220e412181ad0a8a1c54475932927fa076c509895705e23d0428489f7285e28220ecca17057e27f417c899504360e9c42988cb109a210442a87eb10a2237c1758a0f0f1a242411c837513f606aca4893df0a0e09944ab833d069227044fb8a130bd60b2c16686c70dd21a6430e81d90c7252ba0ecc7ef0fe61f6440d828f000202b409d81d88c3b1874314866484cb0afc4fe821b074e214446f878d048a090c13289f726460cfc5048a1303ea2702132c2bf13fa086c1d3884d10824f7ca4887170356213c46388550fd6214441c878d121208e416582cd02b218ac098854703ba1d0c94980ad250e4a0c40c86cb0f5a099418f462b857e27f410d83a714762142283c2bf13fa086c1d3885712590be650782f90942248a17cc507109e231c42888330fc2283c50b838706f227ec501822d13e60afc4fe82f90d36284c2ab88f5141a06f43158c7712ad23d62a094690e7f10fc237462b857e27f40de81e90256202c39f42f98e2e0afc4fe824504864c6c724853f141a06f463b81e912ae04ac17c4507857e27f47d28a0e8537283c283862b05360e1c4ca429b8a0e285c34882bf13fa0a6c50688f111d50a6e15f89fd141e141c50b86910f1a0f144fd87170a8e0a6a478c8f510ae4c62475c5452f5918ae15f89fd142e27cc2c185950d7a1a44122802b048608a4315899506f227ec38b86e710a2213c3f08839118e4c6c29f8541141a06f463b895711d627dc99196af0da62824ae5880b02563e02475d6190e7f140450446e7857e0e9c4fe462b942e151c15f92d113f9141e34882bf13fa283c1c6899504360dec1c489fb13e618ac4ab849b13fe1ac450995370a0e2822315c691057e27f412282430c564e1442887e110660be640582f914124c8c4fb462b82661aec4f942bf928a2524498894d12ae085c15f89f706de27ec2a39646857f0eac122824326462824b5783330d7e25144a689571426056c49a836f13f61654122802b0042160c12180190e621c5c3be82bf141e1b9c39f862b06fa0e0c15c89f30d7a054404d89c1059e451cb6c90e71f1a4c1481746e7926a0dbc4fd839511e223ac46f87f70cbe1b9a15fc94d12ae24d415f89231382087c03f95b0929b0914121894d2c7e27da4a6c931126a0dbc4fd82c5070a0aec1c18a17141e265438b877f2922210447585470e8105fe10f807f02fd24d649a89498706265249ac935128b0e1450b4935839600ac00c8935128a255c4a4837d02a12526348836f13f60eac12282432d5e0c3c4fb89f3058a04cc86849458a1e24d249ec245126f0524187493594261a6c498c37d13e5) (q (ReplayFast.packedGroup 6 0x290c52e899b1482295c4fa878304364c640d5863d052a0a2c42a810d109907d60ec825704ca091412183552646124c0fa8ad713162b3456d85eb04425a1a0fac243048a4c8c2498783249e214442688df03ea1afc19c81532cee01d433a86c513d625da33ac84103b20e6453389b9174e06ac48493de83eb1e0c0fa897f158e2b540ad86299c86340a0fac1d90c7a52bc53381f514c5124e0ec8a87151a29845458a810c7a1e142f58cc286b7090c122932303b20e641ad8a87151a268c4b38a8b150218f43c2892d0d8a4cbc4ab435b84860914991835b06721afc24993b3129e26d44dc8869135d124e56b898b15b617acaaf435b82a659dc03a973913164ecc4a7416583b20a341be83870712095c2c1858b02ca181c132c919092505960ec8293051a0df41608375070e0e240af82eb04865b1c04c850b04865b140ec8257073209140b2891112be290c52e899b1482295c52d93ad0f1a086c0d5863d0bd6479c83e91c3228621340568295007a52bc3d9867502a905960ec8293048a090c2c59323066257ec0a986bf04ca0d6c0b2958d0bd62a1a132c9852e722a2a0b2c35b2abe2a344d18a870efe085caaf92771501057e14685830b16057c3f9860882bf0a340ec825904ae057c4fd8149148a0e241c3837d06ea29744cd8a4314821e0c0d5821b07522154426884127be0a5c14a828b021a1bfc24d8a56821b1c5c420835f13f624440bc81d9073208e412196c724a20d2452d94af03ee1b14086816482bf0a340ec82572dea09941c4838702be124e5218a5d2766266a0afd6f5051a090cb63830724a227d428380ad1fba1864184826505d6076412d82450042162c991840d12760af4249815f04fa1674a148fcf1f7a3f0c7cf88bb07723c3a249c6290925057e1228ff31f9640bc7d990150b5219c408483b902bd24ee010858b04860914991840d0c32076414982c101da59dca7283390f9a1f2c3b688c510065d7ca1493830a0a249e7868fca8fe7182c48c82bd0fe524661228243067e5aba3f9c1d904ae291424e892a8dff008400c82bd013d134620f94fe851b090c12284d126460a341d586ff15021fcc15e8a8712320d5c4b388cf1362056c24d8a6f057a2a1c3c58a752cee01d40c387e11146347c2b34919851a0eac37f87f3057a2a1c24d850d14dd1fce14683ab0dfe090c12284d103b20a4c160892f0fe605ac7a0833912271afc3ae876d15161e1c11385830b1619ac2ee860b0dde238c53a88a51a3e5c223f9c92f06ae1e5c3f9849d259e180c53746ff848609142689323051a0eac0ec82930dfe0b04429892712764e143c7885110aa1f8446f88a512260d5c48c89b102b6202caf4935d0256247648e853f1f01244e121824502d63d0419c89470d7e1d743b696110cd5214e1d581d905260b0412182450b06162c11283a510a2215446f88a5093a125c429816b1e820ce435f875d0eda19ac30585dd0f1e1bbc9ae8d1f156d214e1ab89b102a65cec4b589730fdb192c42946ff89a20a341d586ff06ae233c4d883a510aa22943acc15300420064b3b807501425ce49ae853f274225ba39dc0a5071d1bfe2688243048a05ac19c876d0d7e0af47a093230042162c286840d2ebe365c3c4924f10a2237c28285ef0ddd1416b798a9489a30a340ec825713b6134415e8a57093627549d88a4489a30a341d581d904ae0d3c14982c1125627e424e864b10a62912146c28d03b2095c282892b1222286c12c8245004208e412180190dfe5b1c04f8759133613448a2911d225a412405680c114920f4c89c83d10f42216c163879e89a3086420881d904b2095c1228243048e26dc13e80bf2386479c90e8a4905de0bb430c83d3243e438c90184d109c649e43d092132e021cec3f689828eb30064010809f1382292215fc92b143609140158021048600644af809b00fe5b7c15f8fe11fe23efc17782ed048e40147d3815109ca072c4248ff68dff076412b892b0dfe290c15d87588dff076412b892b093a29140ec825705260e8c160860314b64e1442888df101e196c3c785dd1256244421d82bf0dfe03dc7f046ff83b2096c122823904865b7c15f861901ee3fc4144824905de18bc37488bb0d821fd2282c1d904ae0a342c1858b057a295c282895f0dfe547c9d889d48dff090cb63809909362912282c28d03b2095c15c8a4314360af452b878d249e21543f58021048600640bc85052d8a5b1c07e80a10dfe27541fd8a49090e113452981f11382266a37fd44f149d141615c8a43057a295c3c685830b16181c4ea8505149e056cb9c95e900ea379c4cd45058b06162c282951e851b076412d8293048a090c2c5932326a25abc19895fb13a2054c35f82c9057a0ae416796c506b62784b9c8a2312262a2c540828d150d0d6e16781d9073209144b3898512c625fc3c68fa50c7a17ac42687f723860d748f342c984860914b5793510042160c2c5801901365b1c30382bb048a090c9a880190042026cb57833102a627440ec839905922614545894714ce08949e580cf00fe21547f08ff106b607da164c243048a162c9a880190042026cb6385dd03b20a4cafd86bf0592259cb8f89188593091412193510032008404d96c70b065abc2c586070c1617740ec82932bf61afc198820b2abe10bc98787f2851b17ac3c291c323ce41f48a186ff051a) (ReplayFast.packedGroup 6 0x462218bc24504860bcca9042c982ca276c4d881fb04060eac08682c9062e0b3409989a31f02155c53a4317875600ac00c815103ce187453a42c9821a05944ed89b105920b340998221074a215445281532e764b443ac891c859b091412195a521390b260b28221074a21443f089db1362054c0958e2280f70a2c0b2810d051a276c121824526460eac5118a2f12b608841d288510fc20afc03d812b10150afe382816480f704340b2828b051a07641d58a2312b608841d2884d103a22cc5158851101e090c12289db26462434370807b007a4e0c3fd92ff24ce558415f81131dae165401582432346468425f844d144d0afe9c188030f9600f40ec8245048645bc28394e50c7a3cea03dc10d048a08e412191092216427488c8283015a00ec084807b27ea3182146c6e1048a090c1758919060e0c2431484e3051a0afc885428b82ca0eac086828b14b60b34164831706ae16fc175830709c50c5e0868243048a4164821816513f628e4176819d20690b36145810d02ca090c1228a5b222e461c16689fb14720bb40ce90c0859b0eac1ab85bf05d60c1c31442c982ca0a2c1d58a8b0c56213442088550486091452d9323159607641cc83c3007a0b241ab898505d60e241c3837502b608849c18adb1372299c40181ab27be1f2c0fb80cf29c90b2608689fb059203b415e82cd059e0c5c4fa42c993f60b244a343c382ca0a2c1d5810d04860f0c1ab8511092518ae7d283a515aa089415e89468a2328e41218245221616542c182f122321af43a6838d2226075c4dc43c38486091488582eb060e0c2415fd09d2232042433885a526e50a2e0b283ab021a0a2c521834f06aa1e2492782eb060e0c24428862909c6203c14682850bde0afa145c165075604340ec82930042006414582c10cb60f0c1758307061227ec04d86290a22138e12282432086416481a84e320cd18a61228243222e461c86091af09c7042427188cc8a23090c283910922323ee430c85a526124fac3174507848a090c2d493830ff61ffc97f928b252a45bcb5a90b089c719c4aa143c382ca0eac0ec82930582090c122835702d60ce43ae876d078619aa249c19d21390f0e121824502ca0eac1ab816b06721afc2ee82c9125e0d6e1149558859305941d5835703b20a4c1608243048a05ac19c885312250a2e121810d01da0af4167828b059227ec16689f50a0e3f7418bc5a9007a18642ca82450b06090c9f694e50e621f343e586bd118a200ca149383230a0bbc8d642cd834a0592164c2bd02ca0eac1ab8389070e0d6a145c2bd059e05941d5810d03b2090c88a862b0bd62a845438789249e2144426880f103a0a0c4598075157a1d449d88de706b505960868243221a0434122824305160b248be917120b6464c12c8317021a090c0b2828b0592464c2d491710c32416c122917d03b20a4c9c187fb0ffe499494594d3059a0f0c24982c1059e0df48c885eb1469124e121849322e10f0e0ec82391472251c48b837d0fea24d4545428b821a03b4121905b23260f0c14542c9859205940868595048a160c1218a5b09c60aec1be838514ae0b3c50d86bd0bd64614177921e89c70764495816514b604341498595048a160c1218a43058208941d2878922fa416c8c98f3b10a20a343ab863711be0bac17791950dd21af42ee881a857f1434522428d8b5200f450d938307120e1c1be837510061ffc52e899b148629043e5928b2632213442093df0f5e07641498493058105960b28243048a5abc08681d9052644348b8905b232616a414680ed057e286c9c1837d0ffe0b0494584938cb64a5215fc10d04860914b578165051a03b48be910d05d60bb417782bf216a46540a286b109c6266c52e8547231d0f0e121824522fa44343e687cb10ca200c9c1831785da0bbc85a919509ca4acc8c5428d8486416c8b880ad221a00f48c9824522fa24440ec823912560af415c828b14ae290c3e187cb0f8e18f47d2926510062134a699383103a0b1c15180d50f490596086824504860594886917d22e2416c8c9803d29ca07d63e187cb24ca200c0fa428b8486443401e94e522e1099630c8399007a16a49c18ceb0ff6200c3ff92650f964a2ca6994d50c5e1c5c0d5863d0efe4b5440f83172cc1059607680210032059404f85110135096642d886524ca20140fad4d3058a4e0a0b2c10d0486416c07b8fd282bf00ec37e410d851a0dd408682bd03b2095c146815f02ca07641cc824504860e241c3837d14ba29a44de894b2bd62a3499181ab019e0e94566943d10a905961c48a5d13f6262a0afc10d0576057c285828d021a0af40ec838704ae0e64122824302ca07d452189a3125e1fe44b393230786033c03f8825150107d60ec8257051a043415e838702ca0e6412282431252220c42a81f514b626144a38a6713724c8c06781ab287a2b2a0fac28d021a0af40ec838712522154452885111be213412b81650f06091412181f5264609944a78259135d09963c18957108207641cc85950b0616442c5889b12c61b1438b892327bd09660ad86c50c5107d614681d9070e24a442a88a504ae266c4ab895e82cb05e44fd8a43133629044958a5b12a21e0c10e87170356151c42693d9198e5a3c420803b12025242086c15f051a076412c825705260e241c3837d06ea0b040b2830704ca0b3c0fa89fb0132)))) (q (q (ReplayFast.packedGroup 6 0x150466f492ba902372a494cd690a8235ba491ccb10a8232aa48fc19d1d3122be4578bee923b157448cc917189e150462449178a86151c6e249138aba24466858d10921b3dbc1798ea69213241c7448e6105de39aa483c9df1e320bb475c4901892a312c2a18dc091f715742b08db10a86311247bc05300aa05ea478c1091e0d23be2cf85a31d7123ae33786711e7e4f6c78348bf91f622fa429c5550d624d1a412c33706720cf4173481f8a5a434a365c5eb0d951c967578e968d5306f44ba83e10d511c46b1d82f321b11ad681f82f320a91aae35a86ab03e91a762d5873d294e0f420ecc01903b2270c40f838707120df44c889ef139e4c6442a884b13ae214c9e8843f089a4ef44f14595ae220ce20ecc0190e4a207c0ec82bb104a0e341bc89ef1392275c2ab88f508de11344f143c5a0924204177906c83b30064392865b0b2a207c23a82bb104a247c4c88225074a2154426884f1096210446381d913920f141bd89e313de39fc47593bd0a8a19e434e956110ee4a620ecc22503b2033c00c899105d60e64122824306b206ac1c787930e22271c0fb815306724d1c2aa89d6919f0bcc868471183560b14a1c835f0e221d3c2aa89ab156522f63908550916b1f0ca6a488388fe00dc3fd88030ffa201c3df87a326de0c44441462182b618823acc5450eb116562ca8725803222d22cac5950032207c3cb92cf0c06214a2cac01905d616542c186bd0e9a1d244eb8725274222f4550849d12851c9640f864b0cd64e8439248bd8942126c4994853923e12744e9481f90a6125c40f489b870a0b02441c5f529d6022a429c019123d20ae00c89d6904b00644e7481f80322762300c553037a1fca037c06f1ed117ee30085fb03e9202e14581e88ff318740f447f3845a07a23d7c255266e173c09c47a581ce00ba3acc1ad2722224c98c4751821612c2392c58b0b06182a38ec7150a821fdc44f863e8d4316aca9486a08dff1db43af870e8d9f1744b9546a98aae516a353d663074d006e00d86a68ceb006c354465180365cb2315c01b2ee118a600d8724838b006c0e2461d80364fca307c01b2e65166600d89408a23006c3674507803633e2271c01b2e8d124e00d8e048787006c477435d8036402a18dc01b29250c5e00d94948593006ca4b42bf8036373a14cc01b27350a3600d86508517006ca06426580364d4a12cc01b260108e600d871c82d3006c0b441678036059a0b7c01b02dd00be00d802e83eb006c2cc4165ae5e415a086c73d0ad501ee351857311ed00ae02094ba803305941d5807b0622006418494b6803301ec1888165075600641aa8179069e0c1c1c382eb021a07641228239048607d401590c1213a42cc81a90b10c32169412c9383059219c495987fb10021ffc85b9265110222c494594d30d46545c38b877d217a132414590ba805705941d5807b06220d54086802b151618ac42888392912140c565402b805601ec188816507560d540bc834f05d604340ec8399048a090c363828d20b2461c885916f0636074430c8ceb04ca20e43be873305310a36084828d117a2332146c1090ce2076411c82432212410c88b803b1056075c30c85a502760d7488987d30fae1f64440886111ae4acc351910f0efa1324888828b877a2f1c3fa8643107d00ae03d831102ca0eac1aa8179069e0c1c1ba838707120bac0868243134626e4483899f137a00ac0018789249e1a4c16587d310a2163c4079109222e0a142f1871883eb090c145401980f60c440b2810d04861b8400c81cb070e276c0bc814503ea0a2e14590c283eb090c015867103ea44248219117213a00ec2d282cd062e3bd442491132222132488741f592620a3401e9034805709141219059221645bc859803b29a2233200cc165021a0914015824300320afc0fa8493078642ca249c6e10056090c00c82c9213a0f0e183850f02a10b36a8b95390e110b260158243003224c401e8037206a183c7c541f580f6059408682450056090c00c91192312419c8d7917b218607d4183815103324c247ef42bf80f604341228243062e0afc88c918920ce46bc8bd825902124acca54919b03ae134c8d442bf8dc204341228243057e41648c3910b22de00ec30c8e8b19d6380c8bf873d0cde460c2649180857f04341218671051a442482191170b4a1a8446b88d310c64a2c9599517221e134c889428d808224c2145c317048a090c88c918920ce5b348d7407b82ca0eac086828b00f60d141a48a1b051a0afc18b82cd148605144cd821b074a21543f582c90f2226ac6b88a528593266c5218a5d05920e3c39e83c52f5e294a15fc2bf05150b26521838f06b223c2146c28b02ca01ec1a48345143604341228243222e461c17682ef218246bc0cc87031fb901ee145807b021a090c8329117007a09148c381650dc224c438291ae80f7090c1228165021a0a2c146802b003201ec8219059059240d40a8838d03ce418415f90670e7a0bbc51e42c9821a090c122905920860a2c09582ed057e138a03dc28b02ca0434146807b0e0a05944ed89b104060eac08681d9048a00ac12180190592259c18b82cd02a2072c1c681e7119e262c1d2884d103a22cc4b983c30e7a460c177911287870c5c166802b0042009c1218019223245ec724803d109225ec8cd8971089a133c29b4317848a090c18b911905da) (q (ReplayFast.packedGroup 6 0x16c0c0853f0abe15742b0870d110e4d54a9397450b66139c25f80250115016e12a87770ed21d843d786d10271001e2af8007123a016c382821080b7016c7008e8d123a001c2af84dd09b2131438285131cc23a7475381790086042c06980b3110a2402069ce9d076e3a347008053047a060429f855d0ac21fbc75084170796216c3cf9745014e022e232846880b72474003823b00b602cc3f7808b01ae17cc26e84d9098a041473a8ec91e6e384c79f81790082042c02e827b077253c43db87bd10ce201c3cf87d7257e0fc4b2e80d3026e31440e781d305da25722f9c05b022a02ca2c4c2bd0b01035e02d80b3022a016c059891d01ae05e408240d790ea022c003805b01661c0c48e85af0d22137426280d71da239942c481d71c71035e2d783c910ca1f6c42d8867008a0edc11d855d257e0fc498b8ddf1bf638642f9810b09da072c0e781d301ae1ed446f86ed022121d6045891d00b602cc3f78ecb022a041470a8179262d1fbe2af85612c2517ce6fd898d1c31022e02d80b3022a1f1404585f31e6e108470a45f380b602cc08a87ef01171364003405b800e13644a085a3000e016c13e83f9123a157c382851302f2069404583c9293e21743d185f30cc6389a045c91d0abe001c3828513034a05e44a088750082168c02d827d07f2384c029808b0f8222e42f986631e91250643a800700b624742af87050a2605e40d28e1f1282109470949418b46016c13e83f90abe158420a95bd1b06108c42d82eb1c2a382c40384090d06013c00f97a090eb177443a8006822304446d2491f8a82304a48ecd1f0301244e38185be921b399413d8dfa920f31042a18541188523c63868d2491b300e4bbe4887833a04123f7c4130836384a08ac43b034a0412083c55d0abe24245d4890d1cf504162af870d0a25001e0828107000e1fbc443811509b639da443c7c51e6d1fbe1e387aa8f8b157c2b0842f2c251ec62d682ef2d65041608281070a3a1eaeac581808a3b147434ec4db1d0d14761dc823b0b52136c2618e891cca39ec39e85c70cde39a430c929e820b041c0038eb91d1a3ad473085a5020a08f41f5851d1d461a741dd87ef0fea218c46887090dc21f142af83c90822247c289451d9d723ad439e81050b4a14743d58ea08a3b0fac11e87b0820f001c0838eb91d1a3ad42d2823d0e7a0fac352851d1d461eac75087b1877224723d5c42f2781147675c86a5047a3ad421f869d0a391a96337867112823a9a34ec1810a7e171c750811508d114761dd83eb1d7216943f787f5110e23443d888f91d4e4f6c48343eb8c323a42083c1070b5216b47c241078256001c0838ee107d64f6c4848e8b09863d321f5c0410256060429f855f09ce522c3868513022a05e40d28f5b1c5a09ec12788030f7e106ca7841078256001c0c0853f0abe041c252948b0e1a144c0bc88e0820f0bcc02081071da23b749ed8ec10ce2236447c410785e601040958007030214fc1f583d32916041c9ed843b04f6389c7098e0b0ce21a721f5c2f3008204ac003853f0abe15741f584e7020e1c34289827b2a4e05e40d284bf1c26040c48943eb85e6010400383eb0e7a147447c86a50ae61b84306865b0c5a1b9663988c48a3b0bcc02088d887d7130c7b64007800e3b6208ec55f0aba3c5c5d48f6c820f14fc27393db1212360c1288f4d1e923c1c400873d0ce21eaa082c66d0cde04747534007816623bc0c0853f0402082447883d3000e38d400681d7025607a408288850a3a02cc3b9855d0ac2106461e85410a42206c621410583020f4c6058105084a3802082c55f0ac20fac28e400783020f4c059853f0abe0804104856104fa001c72e800d03ae04ac0f484c31ede042c0828107128e1b94716947f1eb60fae60783eb1821251e0c083d318151b96040959e820f15845ce848f1741041601e8179026e1f5c400824e800f02cc13e80070dca06041e982f3008237f412894c9100205e445884c30abe53ec7264007816609f41fc853f0402082400681d7007a04ac17981e90cc209440038109020e1fec4018801100e1f643e588b11dfa09a400180c30732033c10f895d020a315c35248f1816623bc29f894304fa251c7a68e45001a075c09582f309ce19849ed88f0928f250c05988ef267d250e29f8eb91d3a38d4006812b11aa139c4a0d3db1d2924ee01284be92732c2c2a08b06926b142c2868354925b17a42f68c16925752f41a749298b4251f248ec5c7253d244e944804317ed2406211949e91f70ab4160488584aa221413f8e008cbb197473048bf97523c92310c2210c41191611486c50d4d0c7606c864512710b160ce82b78e1a0d5a0dacdb7092e2df20c0c55d0ac206046d88497092a2ddc15e8dc08303150445f838d0aba0e0c49492691276244c114878f06f2355438d82c51a6e23ec98e81b50ac236dc0c083a910aa213442092cb05864d0c457892302b65cec7698b7d056e24b2162c6cd058a0c741d448fb917e0e342a08561092a36da45fc1810a7e1da43b08941123906062ae892b123a0e1449a8181045222fc47d87730ec2157436295590bba19ac480492b927615742b08383071a24a49348913125608a436286a71b6e125424b931d057a2df24a0c6b10e9d24ee1c483871239247e48f8e60926b590c61749339ce21c343f2492f96fa15045bb492d99c6) (ReplayFast.packedGroup 6 0x3bb2104c007016a08242698e12841337d404382091d5511f611186c508f9148e3fe87a32a05132e1d58354841b15fc303420990ca2014aa54201841a080470882090256069c2918411000e02d426a84ca8a473a641fa8f1d0a3b021c68a44eb806e09ec43942cd8b560b32265cf35010e001c05a87610abe1dbc26084d70a263c9473884d30dc21c3c3378f1d0f8a5a6420b8f1e888719bc38c43eba7920acc9a64107978a246a082d3db1dc5022e1db83b91e6d021e00380b509ae003428e810707d6022c75c8e61010e1b8438680b311de0fe40858de30d4a10641fa8e9d11fa216c430885d110222c43d18751095e1a7c2f884eb0efe1c54003865f0cc64e2a043c00d020e022c730810b1d721a941f583bd121215742b081050822021c21d84370d3a02cc74e8e8d07f223bc02188fd047a017442d879f0fea219c05386110a46119475140878116380408284111cc200340838eb90d4a0fac484851d05d60eac4c48e8d0886021c0bc8356888708f401a805502160ef400380b50aba15843db87c110ce22043cf886507e21d4405384431d46117c75a846707a23a72043c3eb01163984700803500aa10443da8086820b0034083808b1cc2042c75c83eb077a147400380b50abe144c26981a50eee3a7470085ab00aa105c1e7885b1d2212ac71a408b87d60034484851d05d6132c17987e5126604541fa87ab0ed2105c04585970209022e00684cb0a3a0bcc3f283f50ed216b408a877707d61eac20b83cf10b6201c499890905d614340458e65121a171ca2983110add165e0bc93170b2e3992265c007016a134c00683eb07d2242428e876909961c3408a87ab01ae52b4006851d05d609ec2cb8ee0899700343b48e8907d6242428e82eb016623f4432880508fe38b40d287af04fa132c76c47af8ed202cc1f5841529590fae28e82eb0abe15841f587af26be1f147858ed901661eac1fc83f50ed2146c211931710b621740bc88070f464dbc7b083ab062253321fac00709a602d21f5c00d020e0ef400380b51d721a9475083f50f8a3c2c0598e0111de0fac42d851b0f7f134c74e43eb87f208f43fa83eb1d691ebe0068e7705e63d6a3d5c00d1c5a0bcc6fd4769801a3d341798e748e1309ec127469d8a3a0bac2cb45778cc615da32ec0291cc114760068f351d320bcc104c0291ce10606009942c81af38b47a684171eb500a600384d70169003600384d50169001e01480d7025600340038e4081af08240bc855f00521f94059800703023c74494885d0f461474289841101ae52b474c40d7805202cc00380d7027209f474c40d780521f9400381811e3a08240bc80d71e6a4f6c3d7451d8052001c3b0876f0dc21c3c28581391d32001c0c08f1d005202cc1fc8f6104fa3844a61851c830308240bc8029000e06043b0855f0ede1a72104c65d09b2001c10480290166197409c827d0e12168c020951b1e391c260038029001a390232ec0071c8200a405982090b46001c3848f1d2b7a21943ed865d00191c261048029000e136c3f28f351c8219743eb880111991a761e984d92b211976003855f0aba075c01d81370cba042c45f8f028cbb001c084813b05e23cd228ec87b1e3d0b36178936a8413001c74c40d78052001c0c0853f0ec2157c3b7870f2916144a014c0071e62147400387ab09b2136c0148f350cde06041e9855f040208340d385130dc21c2446b87cb01ae147433781810f560f4c2af8201041a136c0038029034e144c37082cd1c11035e0038ee926123902014c7ab098600a475380d700531f140038f1f0052147434e82090f7d147600387ab09863c92014c1810f560f4c1f083df0052136428e402980ca00a49aa42098f5613640038f35021619bc1798d1b11f2234444085432eed035e3d584d90ec21da429f874f0d3a1eac26d818107a61f1429f820104123a840f4865d01ae241a3dfc69d0f56136c26c8f851d0e3ad468d81d71cb11a763df873d0d3a3ad23dfc69d0f56136475c469d8f56136400387bf02f23cd439e88e10d3a1eaa3dfc1810f560f4c29f820909b608040f484d907c2001c106876f2a625bfc77c833710ea57343d584db09b215743df82e5121121d60c0853f0aba15842c687ef88ca11ba3dfc5470a8230823ded2ff02251ed607b8e348f5f3c0c46a8e408eef1ddc02180391bf51dde73a80351c251a265f1854117d117ce15e80a28423011c0a841d385624f320e7c5cf0c11035e2af85610d123162069c50d1225022e1908352800f2474003405b8b0a4f32003c007030214fc02d85bd08e5016e003808b0166016c06984db000e09540bd853f040208240f484190a7e1da43b0874f120d034e0038255011602cc0bd805b0a7e034c06b85a103a638b4108812b039e139c9ed8e0a8423001c04580b304aa05ec06980d703a600346fa41d3811602cc2d083c910ba1e8c1fc800700b6157c0e987e5033a144c3708f611285074e05985a107922194402853f0256139c9ed81d31e325d4474a41d38166001c12a817b0b420f2442d803900aa0ee412081090f3e073c78080ad1cb9073e1e48861116221943ed82f10ce2216435181cb0e62241a06bc08b0166001c12a817b01a6016c7a68e1300aa3a7405980d705e6003472240d7850200dc1fc855f114e3b6c40186e10f7e4ad428940d3883a1054709408b800e))) (q (ReplayFast.packedGroup 6 0x42c7a54873838a115405e486fa09245040eb90a090b3340424a8cfc8b1310e402480a10b1220c6287860c8b1310e42c441c38a8e150461e41bf838606fc01743958b6610e4bb380490729202e24e8b188fe302ec23147e982da04a23f2c2c902011f5e0fe8d0e8f8b0e7c0b580b28a7b108497c448d850e5be49c24395aebe5c621b0c36109362c54baf961686c3328458e848f2ebe32ca0aac4570e5214f424641318a060efa02bc71b043a5c2444f889125ae0eec0d6852711421fa442088a310720e543c38de11bca0d841af8e2928a202bc098812d02aa2f1c940888900ae20c4a3c811288a712cc22947bf8966152ca4c47b58b6610e430547438b5e56f2351c06d00d202ca169c20525d64954327848a80b316ac01f86710772042494482cd05e21dcc42d8861042e4bcc0e692ff116252d416986a302b21c5c3be874324ae231c25580590fe11ebe01d81d725091eae07f80b28ef316ac9bd477785e252d23b9c859261a06c23b7c047022d1da60b7814b1f011d8648c92d08e3f03a498746f98bd61bb2359c7170d651bd61798d148de7118422f86250a7101be091831a800f001c03746cf800e502a352c0070d9d1a86003880a8d0f001c4854685800e1bd233ec0072e85045e003811681c3001c0704635800e18d232ec0072ac918b60038f048bcb001c73c4593800e5ca22b0c0070d09157e003867c8abb001c9ce444b800e5d2a1fcc0071e410fb600392248557001c988428b800e0fb212ec0070d0d0486003812084b3001c1454213800e4f5a0bdc007265504e600382aa823b001c38f4115800e4cda082c0070df103d6003825881af001c37940c9800e4b2205ac0070ef102ce00382128117001c34294e2810f011c07a4029807a00ec850400d806a03dcb684007800e1da432e4007801a021c0458043022a0f2c4328805000e3e1472e93831d71001e003808b0b5604540598029010e157c337937908761794b4c4007800e047404585ab022a010c1e78861116221943ed885b25fe021c338810910b20b4c4be86a2800f157c2ae80b50192001c11f86191bee022c2d5811500860f3c43088b110b64bfc05985dd01ae0edc0438671059a042463096990d461fd43be825d24e1001e05a808b0b56045402183cf10c222c443287db10b64bfc0438007020a19c4166810910b20b4c35182172845041608280c9811616ac08a8043079e218445888650fb6216c44080b30bba00a403a80870cde4a14b5693792b665a6410b873924ed02d604585ab022a010c1e7885f2516218445880b30052021c21d813902f61ce405a808b0b56045402183cf10ca1f6c42d8881016617740148075010e19bc94293792b665a640e89276816b032405a417b8c5a15cc35140b5800e02d42608ef28273022c2d5811500860f3c4328805119a02cc043865b0c1a1b8435286a0820b041477940c9811616ac08a8043079e217c94588650f9a158401480b3015a4a5432d80c501da0322059c0d70116010c059844b10be4a2c09c827d0116168474883f71d6904e604580430166112c42f928b0b4204e40bd8f851e020fde331929482f7022c02180b30896217c94580d702f60fdc04580430166112c42e87a30b420fe408a80870be21a84331867102390fde04585a1000e02d42f584c11de64a547b6417b82f610fc04580430166112c43088b110ca1f6c42d88810b4204540148075010e164a0bdc08b008602cc2258861116221943ed885b1102168408a802900ea021c00380b502f60fdc09c8f6309823d742c9c10b0cde4a14bbb96ad26f256cc10b93bd02b64eba1fbc0b302f6035c13e8ea282f702cc06b802907ee05ec13e876e87ef0fdc3b987610eed0fde04580430166112c42e87a310b6219c1fc80d7022a021c33185eb1d6a164c0bd813908ee3e141fb86a1000a15cc43747778cd6022c1e3856108ee11b46d947698116021c74540d7822a022c02180d70ed202cc2d083ce8edf3c2c7504769822a1da206bc1150ed2035c42e87a30eee1dbc05993d51d691dde78580288edf035c7504769805210ec2b087519936125424b8ca1057a2c5208ac08b0052157c2b084110826107c36480b3022a3c7a06bc08b0052021c2af85612b56200c43180d70822104c364800d25123d6a06bc0d701151c6603293c887eb36d424b8b7a81170fd4045469fa9b63002100c2bd1351022e0148f0b011600347a688eb1dda3d2430c8201087602cc1fc8719117650a2100cf49001a3d342d28eed0ac208040768b830cb64a5434f88ba840339141008f49010e1a7474e469f9dda3d2430c800d1e9a169411f8e4500523c2c79b808b11d649943fa92870b72171c14993cd1d911a769c1803d29b5197e67e8495092e340415e8b368b2f056c9d397088a3b161c2bf86088413171c3fa4201815a3bb206bc08727ed00a600380b501ae1efc06b8e011c6a082405987c51d42105c02a80291cc20edc0198007016a13542608eb91d4e08040d84209805239841db8033000e02d447b84230b4213041e78ea70403216c08584ab1d21035e10082090b2e197c014851d078e001c05a855f0822108c20b85130166135426081790f8a035c7a888e11ced197e01b80870dc21c3405983f90502108c76d45978412165c1fa8e448b2f165c1fa8f488b2f001c05a84d3010e4e0c40187cb2612) (q (ReplayFast.packedGroup 6 0x1b9c8c94ac788364522562c7c5063702ec18d4a97873a2a5a561c5a72e0e18ba560d2051d16451255fc30d1c1e09ec74b4abda5f23fda55dd4572e7d2ae628986dd2bb11a7e01e869e956f13542394a33845a28ca559c6470c921aac37f4265ac460992557c25504e60456186811484cb2abc1324aad9f5a2ab2558c69b0e2a15e2502c6a514092ab6a2b948d080d2aae33592cf1ef928ce1318a32954f02ec0174aa58eb61d9c33548b78b3e22da16dc2db05be0d3254ec1c31886150c6d34933a5ba00744994a99994a151c6054a97814206fc4a540bd840602f40b44a95a0be044c82c4a939aae363c9d98c36951b13747174a8b873e05a401780b302460ce23f8c1c50fe1209e296872e81b31df436280d9104d2a266058baf194a57e46364a879ffe485c1409140942f08b4971967704c604041fc8a16950b098c3f94a8182b25ce20bbc17b02ed290e64c8a4319a129f6022904894f7010c8194a7980925d5253ad18b227209f49014a0ba5a2282c6b749b7936e412251acbaf146a056c64e4a6f996232346578bb119521df4a274a6b82b65632534c64d2ddd299eb2f8c8c94cb0e740594a6385ae1fa2530c6b12e61297e3b187750cd5296e52d84250842480a52ec75d2ae5296e7fb841f2001296602285c104fa253a52bc3bf0a25294e101832714a5295626c843c82cf05a40b38354916f09fc45b4a5386aa08c4501468d86061a32528d12b213e52d488d452f88ca14bc2394a4f817607142324a4d884a3f0a525c41908363f2a524ca49246e109480b4a498832106c816497d92fa0f9a438d6a506ad19fe33f83cc89470d5431389f888ef11dc2518871016d291e9a48112948b3f3420d91589487095c69348d591aa0162520d58f08e528fe1cf81f50dae0974afd4a3da5a233ca29ac3b90a6928ee23b956110e2128a476d3852a7623b251bd2d119e128d66459739175d28ce26981e892ff0d5c4bf46df8b961b7a518cd2b2e7128be6c38d8f19f6355c3228d8c945b09742714a2b8dae0cd2514c6d71685289e98595b509f9289659e869b1715288e36b83388ac3157c2b04a218f0a1bba50fc5ab0b5e5a4c8b645938b621d142c94a1b8b62157c35e4a199de227c420b956e942f036c14c498b85f60c1c09444418882151c2a08c5a8db3262c80140c9873a02d406486d88e4f1c9c1b546278eca189a50ac30706a1284e9029003082e4832508d6750251283eb1781870fc2228c9618c348c4f189c36b472d8e5a55fa506c45124d5282e6798bd31ada088caf04a099ac633c434d8d60940f0f4c21e4a05800e1032501c6a304e128063b2836506711d2e3a3874a93ff1b5c05a49fd8eca0d9419a49fba28e44b417890a093bf277c7c9842321191026003840893f30cdc19c89f585f60d5a4f5c55b098233ba4f1cc8b2d7e32924d1d145134643924f0c7910895277e8419087083a3e424ecc3290169275e11b8355064e02ca4eac129005d1b6639381f48dab1b5436c81f493a3151c60f49c99d9a107c4f849c7892e35924dec22315c915862b084e69373006c37f474b8e9602d24dac1e5046d105620a90ed1f66105c8794415936a108c20a8faa936b3ea420e90e88daf1b6c36b81f4935f189405a49a385da47a24cfc1c70165266e89c9143082a44ea4bdc97b20f91bee37d870b01692636345872e9317108490249859f1e41cc20b907493073f8421091b892ff55ec289497d89a611ba4bdc41f20e525de8dc841f238525d6ad39227201a105480b488ba39225d44458fe492eb105420b8fea92e706340cb80b292e3175cb6a496b9f9a10948b44967891e2d624b1c7650eb61c3a4afc95f1f8210948a7495f883e10847e5417782ee02ca4aec11b0b11256e28880f492a339cc1aa494f8b4252fa0c7c19f031e02ca1f2c5a107ca53fa45bc0530b8222da4a5c191034202ca4a3c11b005d250e1e98b8292834c9ca72423984721d3a499c629120124364868802925302ec059491d838a14e2485c49b1215243601d87d90f964e3a17fc2ff0fa5242e2478d38902b16b4020881492134a2c08649078de223f6957810c8fdf539425587c286cf134c1b346b58d6a426a2c4c25d05c90d9e1b382bd0b111ed6056869c8b130d9c07f85890f6a05ec2d984390c12161400e8e631d7e1fba42cc859091e216424d8d128a6714cc48047b5840e16cc21c890711fa1d942e586350f69241e333960691fb081c21c88fd0eb619a431a860c91fb081c2c4801d1cc602d447e846f1203189423248fd840e02d4299846e86cf10e405181a506cd234638183090add221615d834e891b2d4424b8d4886cf10e447e858900ca01242d9860b0b96497c05181a10bba01d41b3855d07360e84468848d10150d9e26c84db087223f4a93858900ca01242d9860b0b96497c00f836705d20c3cba288850cce19a400e8e631366240445387210fdd2406398872f057606f41c743678872028c0d080490b6623f430588850cd20e741f683670ab923f621c88f98a1e028a429c85301e923de12b878311df5bec1d4448d893a123c5948b4b091a2d62468c8bf11a2235c24688eb962a125c64d48d7968e125c694448d84ae1232468cb25092e334a45fd66716a9229e443849d2c95221e5b884971b31221621c8831014515661ce8559016921ee057869c895300ec254956690eb) (ReplayFast.packedGroup 6 0x47bc685917e905f330c62481d9008e4d2c17e816901ca4f823acd5d3164d177e6fe849509422e1a276d24722ca09f48d3400b801638a2090c72d024211743b3975e8947244451e445f864637d4059412186d62414553400b8946025404780ff01fa142c1aa800b02ea371c4a280b302422a9a005c50b06aa0c1c17d82eb0946025404780ff01fa0af40768431082201d41c48387001610dc21d84ed094a048422f975f0eda5aec19c815312a600bc22c84c1141e29bc3ac8d1f1a2a2464915445f81fe03f404a808f057a01d44a2845f1c3202ca276c43b086e16dc005850b060e0bec17584a3012a023c07f80fd057a03b42188411105613b4baf8c5f19dd13b61aa831100ea29ac415845f0166054c19384ed1c69002e21b84730a7e10ec2db86af070e0e241ba82b10a160d54188830705f60bac2518095011e03fc07e82bd01da10c42088075128a1e742a584c112e23494545802f020624c427686d70c22002a276c6af1a3e177c68a8e27239a02b4843400b941e13b46898d151c3e389c3ff800500164a2c31790890fde473a276c0591586452c8a49153225e13b441745df8d5e177c68f85eb1a2a387c71387fb000a201c97f826922e625b454a49319af238e468f89311a2634546874e39941e056c60149319a3e344c33189309a4b1abc05380bb1c4e02cc68f8153141f283c692495380ea00644e7973912a5117e0e2845e8947128c714c50b06ad251603a8019139e254c4a29738996758f401744a38a160d5417d80fd012a023c07f82bd05620dd41c48437087611b471485b7105602cc25181c50f3a25c2251c3551966128a71acd6d2e722fca6bcd2d11af138b6a03866a9c5320ac05e4c6f86460d8c059487d98de21f47144d1f8d5e31bc71480ad1c5a347c8a74e299c52414a637d69f22512ce659c8cf3177e5cec6374e2d9c52347c33191509a3f347ca0d4e298cc64152713cd131c3e34543fd880325fe1f2c0629085022641ba70fcd1304a538660a98e15ac4e384eb9c8bfa9c232aac2364e0b87fa113c0fa4bd595ca125c5ea4e0983ca07840594dc39aae0af461b8dc327660e246c74aeb95d61284a2a4e05873e2e9ca2246278eda189a701c57b26e9380617395ff0bc937f65ca84971ba125c64b893cd2dde4c2c05a4ba7823e2e9a6e3c43128e929ae6e38d6b17e229ac6dd45db8c92176a6fdd16305e643f23f9c1bd0fe537de8ad912a9beb0d8c0f0838e8fe7153c3f94de5a1c6450c17691e69bc726bc22e4de18f9a3c6a532c49b1a19048e091811f14ca0b8a6efca391bbe31b42f58d009bbf17bcb934ce399c65a8c65685e9195d373e4d78462959f2f5424a8bd88f2b1e5456749af8c4626ba6e2cc99093632b25fcd2d119e2358c5e895f918592f7e8138bdf091e2fe20c2c1330309370e5ee8d8b19f630dc3c595b89b6f5bbcbaf4db389265d7a6d8c619128112462488cac9b074ba45bc84971b6535c6b7b8e829a0f341c24a8d0c9677564c2508495167519d633a86fe98e331c424a8c749ad329e41b34d558d922a3c329894893c327841a64569893615a2575caef092a2baa6a4cae909422fc26a3cd0d09422ce2689c0451a2527fe1cf89fe9a7358747bb80b48db71b6c9e64d378b0a15f43044d29a5a2357a692cba52c822f6268fce8b14f700fc53d4d13807a010481d493180b23454919893123e1343e8a791ef126248c202cd1511d62456489a916d20aa01648564d0b8cc609f465f8c932766305262fc76d18bd340e3b687670d1f1a3c2494cfd8616307a29ac6190a69234eaa087768eb31d64668420d8b0e08323e3c7c711a5317e3b3868e925b24b462f85ef1829314e6298497161133e6ac4950709425622677c493091533ae65684a1162d338e64c8d8d0bd6362a371c03f0dc5337e62584951889334e6258d6b27663722668cc4b0bd63132663d30b0229289e3ce8a26941f5ce45078d809987005c99d4759998617ac6e58d6d0eb2370a661cdc91ad61d646e04cb38eda0ce2655cd0902b62efa1f2c41f07c915663cb855891b3108446c43f78b3a0fda412c16b10491dce021877295af16a42944849807e2122394c68b15ad114e10e92c2872b1ca422941558c9e05521b3c39506cd3276219976e99370af40ec411584aa0452639c5d70169318601c977a98b71864bcc43c18f020f021f9c5a107e50e5e1cb8e50857f57d415f4c598912515a62bc49717d5314662887870f02372a628c91b189f359424b8b56989300549814c418c322b0a126c24d2271308600b855c8a5f14bc2364c1f88da1194609c54b08e526564ca830e933b2ec46468caf195230344ce8c6e98230cdc38689f8981f54ac5454c01901e0a125fbcd6f0a8e30ba5f7c3352bea05a2515ca2b04860cc25e3cbd1026630b248dd2d128e24e14681885502b622946df8dbd1236311a5d4c331066e091436b4507abea141a5d3c1230165289e28986d50eca289a5d0c5471b1d2e7610d93dc96971c5c9ee4b198efa1a6c3744b0b84462f4a583cc8b1996095c6914add883647f202bc54300ad1b5636a80b495b716640824ad98c9a5b9256bc36505c5117e05d845e95ab1a8c96e47e98982135c3f44ad386ca0bec2f24ad1a8ae10f2567c72101692b3620c9018959708b40804ac9a7d24a521f9c03f07e5051e3c4924e8283051c0a0802e8dcf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaf433386690a2655ec5d688eb152a11cc29f849d133923ae55e8abf0a7a104c7df8ff91d1617344754bad80b2144cabd85dd0576196c5d64bab957a14f45d54bad94fe322c65188ed18f512e615e865b14b612e458a48eb8da20bac498480b901623aa5d5cbb90c752b0694783ce80b30aec02c841113d75b1c4f596c7057a196c25c8b1693d711cc29f82bd0cb612e44ced2d11625253e22c802e8d4f082c05e44b98d4e12e407b8ff729be3f4a25ccf8f20e600e425c905a8d4f400407b907c8973170483e894f20e5093640894fe819312e486a40598192270427f82bb08220af432d824d071a29fc02c8c8d195232c43228cae849b0e1c064c0c909fe0aec208865b049a29fc4ce424d81920aec208865b071229fc53340c9849a0aec2ff85f90cd2199c2ee8411057a076432d8473277614fc1c780c90d7e29fc3538c1719824ecc64a46a7ac5e1f245d58bb7176a1a9c5d6424d88220bac32d8ac1049a186453b89eb23712f36113821d15bd2ee60228fbe923f151c48f4b87a4063fdc1409138970b0acca2b46ad8d5a1ae40fa4b39884652b256ac5a92a22094a4e4d00505e63e9a126c9c904992a9e8f0913905de481a545c87f15152a5624e8b169517290c7e948fd8b5223f41274a83ae26584a53fca772dbe310455e49eba95a27ac561424d95822b0c1264a77a23a45c413d8fe094e7003c7738f2f18b6383a351c01f0d4529be08a8ad4880f102c2034a6b8c322dfa529d467170528d67c7907d0502412232cc0b507da1962518d1431a2a480a513cbc508a5283ea0093bc93eb122c07393c893d7186488e49c9adbe2b0c55e45d58b664d32203d57b080e3eb42ea833692e3195c4b8499f81ee2c524b8c0e905591a8e00e81c90d450cce36b833292d357ec99649658b42169c90e495d974e0ba2490c54b12412516910914505e60bbc872950923d124c67df900505de0bcc7f8895d1f4d23deb6c914690fb124c4a447a98d464f223b7cfff04f6463a296d00508bf3ffc39e900285a317343044295974e0b9a133c4930909002e005839f069a0d5435b800b073e0d34183838707120b4415e80ed00160e7c1a682eb06aa1c341338a79086e0a54186852d08be106477797051d3d14b672984191c8d0a56186839f07422c1cb418501073e0c341d08b07074a213440e8075146a28c42968bb917922f94747829525a914b61cf830d07422c1c03a8a35146209f447b4267801e099c717841f08bf3ab47bd87b51ded0b463ba87630742028c160843b0cd5099e0078d1504ce16ac75b4267801e345471986e31d1d059e1338df705da0bcc8db408b88e611b429689008017022c2df808b001654c4b7a82d114f201241aa816715710b4604582d106aa002c22f93230a251a3e9158e8b22c5117e00580a3057a022c30683570b6e0e241ba82b12dea515c52996ef279a161451342d1811627d2146d2d11aad022e382800b014603fc07e96ff2a625bd443e808b0ede077c12c408b8016028c43e834d0da603fc07e82bd2dfe54c4b7a80750e16140414689ab071a0dec49881c92a5602cc0508153009254b49fd8e1505a2139c6f4808a85a31d2c3a384c10d1d0a36280870b0e1a002c051887d069a1b4c15880ff01fa0af4b7f95312dea01d41468a79009216f4269802f181e05ec1b182e71c0215fcb1b8e37089a0b4422f87a9093630142a08bfe8f531ea424d891b9b0215046be47a993ba126c6eb85411ba5117e03a845f25a21a2624d8bd888bf4b444c7849b044635dc9be93c485a3028c15e807505a228d422f84ed0f52277434447a99ac615046ae44ed9b4215046cd445f89da5b4c69486631bf50a36385870d0016028c43e834d0da603fc07e96ff2a6254b44a2845f071e1ea4239872d051a272425147a98a02028c36980fd2a625bd429f84c112ca156c4f5891b0f5234e24b2c0a3057a304c14689c912a74b4424d8cf688bf0c8c498899f08bd25161a6800b01460ac407f80fd06f21fcc22f952b014225c4a3583391f0214fc05182bd25a25a4222fd2bd08be139a498c32301660d8c0e447a9aebe33bc3b387a891ef2ee45e488f717d121f6005833f0e16140405180ff01fa5bfc0bb9531070e0dd40e489ab10f9246e051806714f23554206881f0d4921f605183752dfe54c40e4887d057a01d46e1849b19a521f605180fd057a01d46098a792cf635645ef85212e7227740ac93b31a7920be5ef81330a410f56247849b1ba10b46b168a36851b2a745fc4107857a35c2005c00b01cb1c142df405999562ce2005ce2909fe10ec02c850b001610dc1c4865b05d601d40728375070e3144967877b123629cc6b68c2f14ee35040838d6e81cb0e2432d8c4908da304c4e08aab2c5e1dec239853f05d601d41ba92d10ace228c3f080e5278a2e6c5ed8969179a25945e240e59a8630cc6bd8a7f15062f1202cc43b00b210c400582c128ce360a02cc00b0582142c1aa8cc31892076402c804907aa026c0b480e500ca39cc14682ac80b3002c160850b06aa20bc1c4850b0f3a10c400582c128ce0a4c1aa831105d6312420882fb08e60e1c60f846d0a7e130430889af06521abc5c28cf90bbe0b4402c893107922b0c42d926510f924c68a7912f2dce443c8a5911f22a6170433883bd25050b463578d151c3e5bacb7487fb0d2647b497f82d123e2) (ReplayFast.packedGroup 6 0x2f6285850d017a0aec1ab4169a5a22d5a05ec36b0bfe17e4217850d0a160aec1aa839f0622316c15982eb0cb610440ec80bd18262704239823709ae13041ba804d24a239c417d835b25ee0f2c053816918221b5c308862f239e02b484443cba4a20f2c31785750c323f8c8649173223e47b4492462f8c5e2b54461911f20963f043e5930887974034844915101ee389a1adcd150796216c42f92ff25160d6cb49929514a10d6e8b6905522b244d48568eb111a902f61b585ff07121774285850d0576316c1aa82eb0cb610440ec8eb505f608dc05e86bf06521b5c313861114ce0d6c22b855b123234f4828914d175a459205ec3750bfe17e41cf82b3057614346b282ab112e18a473880bc86d70bec286850b05760d541cf8c5b05d6196c7618389140e29745528b851a8202d419c877b040614344e0962f08e614fc26b836b24a239cc4e64ec39d86142c28682bb07123ad45334ec3860e142c28682bb18b60bac32d9251087a2e14739cfdd13e60be430c8bad15aa5ac24e6d2d1139a159a6b2c42f28064c3c074820b279230425accb590942558a4dec227137924ee49d84628b1339cc2c4415183be05426a0c76d26460ce40b8940686b7313c1ad83f4999b075c9ee40d99ade359c6b28d411ada333438b80d898834f3462094b09b9751246e54ec18a8e2df275cc64d2d793ad61c1838706ad275630e89d49d5f08949d480fa98e709ccb72930b18e5226644c94fe9bb71d9c29d43fd87fa33ba631c0b919dd317621e945700b1220e2d1888295a71d6c56946a999361aa2064c54f01911e561cd87948a6702ec2994947848a251a55ac1d9057a2ad2550c1d9057a2a824f3c1d9057a279a441c27f11052b161188ac49267090c49945938e92164a569c76715a5314e6ed8c630a8231724b6c0f712d90ffe1ff8e789607314c2508b0318a51e9e00a87a69d57052c0a1802e9bb7151c2a18dda9d4f1a9c19a49b38cae03a44d94bcd84462f32751c0f71f9d1b563ae86d4913300fc44c4ad195a25b1a750c2272bc53a7e5d382e098b7316c1aa4e75ac9a2d5a3b8ce750ee13a767c48f8705e63e723f8d1f7220116060328580890f08143f884869c9b1224a2b8e4c9d331e94249926a9d2b3b34212956e9d23075caed4c21ac3630841704e8d8032274a72cce59069d3a260f181df02f5355600b95a8932735544c991530b3e453a743c2050916293a73dc32506ca02d273cc7a5091539de24d84409ceb126c24e8b409ce70e741704a0d805e1e945064b5996b22d7a204ce3108110eb61d6879c882b0bcc20a4e718d464b72556d3231559390e721841f084240ba02fcb5716f6017c5ba48c98d8a2322735c07f255539a657c84a1184539966608547182d398695e84e684f30c8413c4e5d850252b272cc6d70b2939466828cf127663072726c487090a039cb5e436384060d8c19c432386460c944d9c369136602ca723d02f04f646b2722c28104fa3f7a721d00f084a48c2720cfb31c7b09f47d04b59892a12845ac4e399b5612546cc4e3589fe4d7a70dc49d09362c7270ccb1509423282455c63d1155380625084409bfb017425540bd817a0ce23d2c0e30f4937ee1a382c09bef3d5c9298d8a9baf140c2b84ce9a6da16b41298ce90f61374e0ce83569607125458145958b2a0d3a6e8d133221609fc7de48c98f0a23245104dc784f63f8a4ffd25b04ea27fa6e1c0f71bfd0da60598369052935e60b483389aab264c2d685a32461331e66392dc9a8751dc65f4d3d9a2a465c13d90089a7306f429b4d3385fa386a692c07f0cf5347e7e7916b04fe4462687ce8b0511342e2088ccf834a32ae9cc800a98f70d1c1a4800a8ee334042508b368dab1d943b687710da9048e09182e486372e9c18d4c5fa8ce496c4b84c5b867a0cec0054c51828a4cd2560cac10c5d31062bd85850b0e39545144c0faaa63b7c914841d24612ed633385589757125c61c4ac79a66125c5a44a9596c6151c57e4a8b88ae1b5a53fc22b268207a2539c54327a5278e36b93ce9307118c071848a92132424712405993c6016432d898314fe3262516ca95193127aea8a856a93c711cc2ab93fb00b20aec32d89e313071b644c18619175627aa4f1ca7f13c527aeac186d916fe2ed24dcc9b9158e3f024dcc41308423f0a02cc50d00b124c608d85e4922b19ac32386490ce9243e2c295508047008c487891492132ee4703414f893a2cd202cc0590576296c4f540f5857a076432386491371016602c85fd0bee1e5c15e81d90cce1bdc2ac82b301ea0e7c3398a3f02da333c4d780bd8416053c05e40f585660aec02c87010c06196c07a830d001e3cbc7078f330b4e108446d8b0710be242496840f580b228b415e87970c061c0433382b30cb603d45458a950db2260c14d8abd0a7a186401f8fbf12622b5207ac0590cce0af40ec86f70ab20aec51685fd0bee03d4aef838e945b196c516800f1c1e10845394a2d80b20af4333838905d60acc15d86030cb60e1c5168a6715165b7c14d8abd14ee00fc210861915aa3efa5fcc2270c7d28b615e81d90f2e1bdc380847308da135c4d78a2d061d2ee630c8ad48ac314042b09434976f2c4cac28b20976b3e3c8399069007223aa011d20300463fda5d6c03f0c75267601f88eb8c3218ea25cc0b908c5016647596c700b212e2475c2bb00b2)) (q (ReplayFast.packedGroup 6 0x10ec031498f9a2629ea4a9c05b0d130ae4005406380b632ac02d8d6901fa122c15e96070a3a18343ba94670e3259ec07f807500c65abc339815312a60a544c783790d120ed4239498f8ece1d7c9d2468988e614fc15c805b057a58bc4c7856711461f8402d82bd28e61a245e84953ad5e0b0c239853f00b60af41c482d505720e1c968962f131e159c44f8841132a4b2c4a949959a8a126c69f4953857a35f424d8d5c82ef519498c406380c6011c07e848b057a581c2d8851d00b65bfcae680fd09160af4b0385b10c1a018c023805b1ad211cc29f859b0a3a5bfc3ba94670e3249f4b3d847501fe048c9fd85570a0205dc0e4835912a5018e02d80a100b632ac07e848b0eea03fc0bd805b2dfe59ec93e8d6908e6155c0e4835900c60af49fd853f2c0e16c42cd851d28ce1c6423a8a1d09ae265409189538572254c4d189f11de2104c1e4816710b61e8443383f120b5254e72882bd12a52ab61148b0a952f003c71f8e972d2a3b9a545c0b5064a19f23dcc0370f710bc617894c694a314fc9f28918946706940054a1f802e007c04f406180c203aa1adc20506b527be810825f1f2d27b666d82571a6127661ed804c93a7515c556415982b234b24e8c4b312311eee3dd8d90939b16cc1f349c3983a33c4abe8cfe9373126c625482f80b60af4417499189a610f24a6c48f1b9924f62e892de926f24dc2128acc926f48e420d902e925b357c61f8da31cfe36aa492ce771539105620a8c0e91ab34ac5f08163179120ae45e89010e9d1f9654586268db70cc436d8b428e774c8ca46840e8e2316a420446c9a3c2481c89c82ef1a0d0b264dc965305920bbc20991e28b07162c2c186088d1f1c448fd916d05da441a2baca1f25ed11de33184768ab73ed414090ac890f5894b0343178176118217ad14320fa487443d921084630be46d889f281330a9c4ec4093a5a233da037c6d509f9016e243806f00b6024c18b81e105e9024e243823101fa0af404c850f0c1a06442ad805b012602ca2adc1a5090f01bc15e850d1bce098cad08d7087870e1c495431b857a3712172c9d11a210b2656e8ff68253253455a40efa45e1094806408d871e0b94396406f811a03f4046806f057a0264287860d0252016c4a58093801e1c94bd18e96811b0b24094808d00b603ba046d67726ad01be15c806f0406023428782eb04c60264103820500b60af41c4809310560f0a049c60d1232156c671868e80df04a4046826300b611cc23684d5017624f40378936811b098c04c82bd1062143c131809901260234102812900b64cc418d87310d5e4fec15e80ed19c641f490e91c300524fb218dc38f152e00644f789ed138657c44c84129834a067409442f588e620aa16bc2ef19d10ab62b882ad12e258aa168c5ab294d04a6158850d057a03b416492fd02525814b22801906c10b26286823103270af497d8d708253016c094804d04c6016c0c9823108e61f94260898a82530ae428682d712560e7c15e850d032608c409482631c6235c2094c92b073e016c0c9804d0462098c05982c908e64fec49687e880b7016c094823105a202340498099028a134c3fc82d78032274a168c145034e134c7c0405b8e7603f404c805b1c6e15ec15e82d10252140c16b8a8f0eea1c942ba42d78e76026471b85830afa15ec15e8093011a140c4a58a8f090e35c202dc12909b2136c02d830f06ea0e2449e82eb0e76134c281850f07be0af404c82d1012608c407e82b112fa0bd416b86c90e4a0c6c4a542d785ae2b12364c099012602341188179057a1b24228802f02062e9c46a89251e55235673e8e4f1eea4c4c75446c9857a03b436483612bfe56da17ac1911d7e0f0a02dc4d902521cec269850307be016c12280990126023407e82b9152e0bd40498245011a026454b82bd05a208c44be838f1bd215d43928e9f174e2b122bac2bd01da0d8217ac72b2e9a103202dc73b01260f7c04c84d90252143c26d897d03220af4168808d02f203b407e82b90562016ca5885750e4a00644db894b152e02ec0178103071e1cc417a8ddf13990bd60148ecd02ce268c17a93ec8aeb04a439d83df03220ac402d80fd0ae9016e9a8805b145515d626d84d3057a1cec04c82d1025205e4a5888d50e76064404c82bd0aea3afc1e189d393a6126c4f345758c5e126c2ba8c14939b438c8a1907d2626487239dc231025259dc0d3459fa9321cea0d3c4db034d04a60d28129028a28ca2cec5ad2575102617a91690b4a45aa17ac5a30b3e16748b64129833a0ae44e684091256006415e850d258a130c0d281930a1e134c11880ed25f6098c9288d711b2e148442c8d5907c21e1cb0087e510a204a416e8833058626241c782f91fb23f744f9873103ae4fb412482f488130ae428689cd098606940c9850309a608c4495839f25f6040413180db08120af407683611ae21d9cb87846e939b08c40d289cd25f6040413182bd0a1a0064261819313160b241f08d70939b143426181a50326140c11882b1057a03b497192fb04c610246b8836107c259144c587e4937b40bc7d982f31f950b462d982d0925b0914118838f1bea0b7416487c4924b2a74629970d1a86151c49648d5a282479490b90e12e023b3a168c2d106cd18be64f8543181515d62a18cb887971f8444693c52bba13d21b5c22913790d6e10581290f49) (q (ReplayFast.packedGroup 6 0x41da06cc09307120ae428582bd0f3a0ac49e68093071252c42bd85851456054c2eb80950486515c04782bf06ea5aec07e848b057201d4663887300b60af470a409381fe0ac49e685d70b0e1614a2b94b10a16023cb5d94b3048603f404a88071d4e3a1c0498e030e8a1d245374093820e03fc15894b1279a175c04a808f01fa52cc2c3880704863a9cb5d945709160ae42858063057a10443ce811501b214fc5a9846709ae048451c8a31012617ac63841218d5e27c44d18de502ce263c30c861e81b3041c02d80ff056252c49e685d7012a023c07e94b30b0e201c2bd85851456054c1218ea7251a5aeca2b848b0572142c12a8075057a10dc23981211c260362083c05b01fe0ac4a5893cd0bae025404780fd2966161c4038bef014e5aeca2b848b00c610441c6874b022e10dc15e80ed08e61abc364898f07922654432886f0f9a041a403c243174e1f0465982948f83090c5d3832b125200ba3dbc2770b0e2572353d145209244ec89e86631475189e21894668c0b016c93e845114f211b22ecc05b057a2b3a2dccc8f19251676002804f051e0a4c96e441d884a267a20bc49d1aad09a63538627066d022689082bd04d245d42dc91cb237a33a47f380370b3a02242088a7b23b210748e984170bb201c444e91db2ab609dc8eb91b5062231a2044c26922ea0224bad91d2811302242ced1bd04d245d4140859c811318141758055006e46f402d80ed01121f0445c87b723b2168caab86e117451ede8de826912c245d2302d1bd04d245d407689590b3917d60328437013d16e613491750b7247644b091bc8b7333a47f3906b0b5e16e4a7f959710c916e6210841f1fce018c8ec459d92c247622bbc281193109a66748268882f0af4208859d23b216c438186050b9a474c20b85768b3b108c2bb42699fce09ec02985f523b234cc8de859d23b61c0c134459d81da1672134c03700a603b413d80890f6e201c02d82bd25b216e4134831106a60bacb194d33857a1044210841b2396474c2d985cd0c0a1c348de45f584f600dc029805b01da17042d184252d3a022417587b70f82201c45c936f0bea0c443708353237933a602d8add2379258615e85cf25b2476c0318fe700b60ac49968311064246d4890896119d21fec97f87770226432c26391d69a5b18349aa805892c30bcc4b04ce98b5a00dc12988cd12c30bbc86591b5075634ca2bbc4d92395028689b80a1231233a48fc85771fea1094029907101ee25822bbcce923f215dc696841f23e6012420c91f51a8206948f54577a26e34f42bb4d4180ce10b404e45778142462467491f90b8244dc13e85a30aee47ea69ec03d20e134b667491f91a5a47d40509189226e09f4838948723f534b669e8d2d23e534f689b8ce923f202848c4827d2cb134b602d8ce923f234b42128a791fe934b602d8a79226e03b4050918919d247e47fa805312c134ae2e6842b0c1133a6050918919d23fd489b827b1a5647cc21094ac9a57136c86d80a1231244dc6748ff504f634ac8f9907101ee47ec2d4959f03ae3d4a695c0a1231244dc13d8421262e4fdc0bc91eb05d60eac3868d2a99d3018cba091ea94531c34a7044ad884253fa050d1fb095a3fd40509070895b12b451491f905660ac48fd9137272a34b4208843923e6520c674885a9a5b18349a180a2849b093494340a1945247e425691b7052644dc98382eb014133a69328ce920e128a68fd84ad236e0a4c838928724ca22ec1fb44ad895a47e4514866323f528a68f58a29095a47e48fd8d2d20e1148e2d1828108fe10742914d2da26e46dc30c8add16fe0a047fa4a29a26e12b48fc824302f2515c8fa87b91fea4f34a58857b0b0a069451441898b46148c0c447b98b460a0420e80550f7112b625690709a570d5c8f544ad8e323fd405084ad23f5344619f8260895b0bac89b938310061f2c38c8ff5261246da050c4ad014247aa256d1fb052646ac8db40a1814244dc8fd85a91a220eac16091b70cb612b494a4d11815a46da050c05b0e1a2e8a04fc09f00b60282687c0632a5d33a61499287236d316e386812698a71f3446283f686cf59bc1b34c1180c65d023d5c0fd0f55303e3ae879b0b292f86abd94571e512d0e3c486e89617028c02c408181022c5a502c4f9140929ee2d981ce8cb3263c94b463392c61d3a203c40728e90c8ea6a93eb0a51048e191812288870ef422140bd857a02f2243c43f27a110ce0ad96da85a718cc9c24063857a018c2198c9d0a021832083ce8b02ce539481c82f3210102364d7865880c70af421d8063161602341c382eb05724b1402d8d6901fa177403a80ed00b60af45568a6719a6041c24586372d220e94b3c885114f6203c687408d857a10ec031808d2ebe35c2046c05b00c60ae407f82b10e322c2c15e843b0c1a1c1c37b92c50a3a54c4b7f80750eea121cb1b8dcf168602340a9805b057a0b4c5e4c49b17e10b4eb9c849b1ad50236b1b82b900b638c460882d301192d0e03a8d5717ba2a04b9c8d2702a62872585c2bd0876183438386f70e02016ca98806301fa2c2c24596370eea37a42a68dce96170af421d8d7100c70af421d8d3700b654c40318d69183d2b761d5800a8b2316440138464852318641484acd861e587a562d2011a2a45024cac995113240e4acc904894f744e483987b52371265644c908080c7) (ReplayFast.packedGroup 6 0xbc6a2b8db6810f01947898001010d0b365c183d31b050906afe846e8363075c81441378f9613c208dc0ad0235032e9c68136816321fc041808515d1014615e805b176500d61db8671006a04241208773059a1de4b4c81b102fa216c3be92ff00a21ddc17881ab0195014602880b10f3d01de05f80770021010e01d803500863e42065ce9b11ca032a168c21b2a65026e000809a83630b440d84a8398aa2bfa1f9c42507e5201eb508425100d29e621b8caa94b3019c216809e84130ee41044a4fa8ae4f2421e4821ab862082151c63d054529363d088492f565392525c0490b7128ee05685a711b128c6181929087ff01641604249877a0922010c02107fd0da63b5836893ff01246a049dd80d23baa4c7c3c7131d268e0719734933f000456549958ed62b4a4bdc063014525de031927292c308a4b17805b1d412516175894492bb090c4ff471d8b4e2b02345c7810e390ffe00983fe86d31a2c1b449598b9a2a0a2ecc5d917a903f650b80fd02b249643b392b6929b4124a569072925311344a4492780365cc2485c453178a34fa478cd9516d511762318c6308b922e64938a4b14991eee3dd920b083640023ddc419084a3fe2223cd8f0a8236221eac7cd10ca1d0a0b7c3d51c71056615e80011ae21eec02d8cab056254c40ac839f02ea55ec3d58ef9279a01242c2852e82b3000415e82b91ab2016c5ef816f02b24e1448588510fc2407a0acc001057a0ae46ac805b17be088403a938510a21f840ac818682df016c0008cab057a1eec03180ed2dba05bc53c897b088e2714ace897682df016c00096f52a62018c15e80ed06c25a2c3b6875f009253140b795d88ad30af42b447bb80020af43dd805b17be01d415c89dd1ab122de9cf93c490e720bc42c47bb8f76126c4a6409d809210dc04e47f984561fe242ec53f08de2462403cfb3083e3ea23e0cae709422f92373c7870f1e3582364c4a11abd1a9e353878d0f063722353cd6b0efe35ba30fc2f3246116f670d8e188b3b1cf419144a3a286106489d4279a15e128c7db85bd04f24412251d1070b3a43bc2d384a3220a42bc02286a70c3d09e613c90e68b7b167487784231cb916762de843521ce16f42ce92c48d3f4b4c31545bda082441c882869f1f6e42bc364827d21ce16f486146c9a20a198c8578b7f0d4f1864867469fa20e441482090af0d130a0423f87fd0f46109428f46158b4e2b22309d3eb2529167686791070c32184c2ce8fb70cb65e748574613a1ce184c13c91048c2716747db8281215d167687382bb146509e6309910709463edc8579041219e16a42ce80f72612567413c87c28c27433c883829309463edc8d590408c0b016c5d1459d89464c847db4279a4ca0d6405684a31f6e00cc30c827b0d3a430c17585cf04f20284a2b859d058e43dc1dc84aa8be30bac1ab45b980ca027a28fc5a30cc649b45bf44a380c65d04873436780c60d9a23bc27f16710a2e2c382bd03b21b5ca46828b05cd111e89c841f22850fce07b88b687cb003c7378e972b323cca1e4c49d2cd10d2e10282f583fa07a2156d559147101ae2b8897100d60ab215fc76721aa3df2124c24129ed091e2108ac28313016c1604151861a09541cf839b1a1e136c47880588247539c7bd411b807e147a08bc05b0695041e37b8bb481b303647df9143227237bc88640d9938a52b47fb8681231503161868e971c1e3d0c34040ab80b60d5a054d00505de3fc2053cdc722e5000602d86890001025612e8122812700f4a724001886e0002047c27d290d000604980630822000483e907f20b641cc33180d88113186495092948053198c8a140018052024c07f80fd011e0254031841101da000408381170189000615e80ed0002029c05780ab015202b477391c322e23b9404491b9238a16842e083cf07e6198c30f83e510ba19fc30886150c2600643d1821d08ea293c01785f1016651143c3815302de34ec98a4029886200a208bd2050cc6480a083c9652839031635780c520fa416c83980d994b24122062d41d14ea480c89c9681237100a6122809301fe03f4047809500c603b406c82eb057200a408b8725136e2e9c01780a7020e02cc0a9811b0242470c8c8920b2286487411f86190772171c1248247128203141ac87c328260b9a090c6630dcd046e02d8075057a35acb9c8bf0822f0af40768cad022e198c090907f007a046a090d11d228a111c89d411b8b4656748e295692375045e8e1907d22865a2490e402980c6025404780fd01fe024c12280ed082210dc357847309ae045c5d3802f014e046c4db8029018a1f3443294ff14e9046e07f80fd01da018c21b8117012a023c1228ba7005e1814239853f05720af496885b8822f1c9454b4107848a586c05d95a30afe09a206cc0ed00c6016c0498095048a023c07e80ff02422e9c01780a70822041c06c8117023504861868e971e5638fcb828ee68237046c1808f45286d045e02d82b9048a024c07f80fd011e025403180ed08220e7c702802f014e041c06c8301022e05441c6837903ce2704a2384a2820f487483f869f2289036606c907d0d3a450a06cc663020e036483a410780521a7c0628c53223903664db9049031240e2049c0ff01fa023c04a806301da1044a5982b129624f34a2b85d701260bac15f80a701b21f0417a86a70d3e41d4834907f08ee)))) (q (q (ReplayFast.packedGroup 6 0x3c4984561801e1582351c00f14dd0a5600782948d43003c351469f801e373a343c00f174d1a160078e088cff003c4d7467d801e378a32ec00f15b51956007874a8b27003c2c94635801e286a316c00f13ad185600789728bcb003c4a545c7801e1bea2e0c00f140516ae00788528b43003c4ad4007801e001a2b6c00f0d9d157e00786a48abb003c3504525801e1a1a28dc00f0d0913ae007867c89a3003c31a44a9801e1972248c00f0c5911de00785e4888b003c2af4439801e15721fcc00f07f10fb600783ec8557003c155425d801e097212cc00f04b105ee007817a820b003c08240d7801e035a05ac00f016902ce00780b2885b069456e421184224e0400096fe8857011c77c80012695108e70b895c87e7003c3c9872107d9047600782bd03b24ac408e86ac87770eec4b388be8777127445f408d801e1c1c04643a797a601fc6464201840235c21d0c21904362f4c02d8b56873f081429b439dad9652e21cdc4ab11690d460ad878f2bd10b7600b82dd17dd0c360248a58852f192ca3389f4849b169c126426b8b6634aa124c2a72791083e025856c840f192c4ac978483bb151438a81ad0436215442787eb1096231cbd781dd1a3a149c994810b095105462f79558825b00f42d483228187075c17987db0f9a2014061800300fe2052091c929089a55da062c399115501de2488c98801f04b400784c309b6136406280770e4a3a5c71f8e6f1e4e3ccc791820f05e63a4203bc151049201dc1cd8123146638aa091cf83018a3dfc23f87fd0f460c3413e85c128d901de124820f00ee03141358297040e388401b8f7b0246093c3ff928b041e031409692a71ee10a5e062800f061a08f41cd800b052e05e47408a5911c223347aa8f670ff60ee42e381231d761fd43388f1084d70e6c519824906a237cc1358df905e6389401e866312110d462128249006e0c34029827d041e0e841cd835104a24ae43fe80ed0f464fe444a4351861a014c2e0839b05d6220a124c2491c663adc0628ead061a37fc75981ff806607fa03bc077018a297a107c0c50b463b1a103c0c5061a09f413d8e2083ff198c1f94077801e0f84007804900ee07fc0c98df682a3136400740c58cfe0314096c4d3001d0316135812d03b2003c2d98077061a0e743ba820f040e0e7c1a883e71bee26a400a80170cb6122c93585cd0d3e118c308858d05d2031413d81511e2a395c77d8e8505da25b20a8c445061903161a88077001e16cc1f38015041e1dd44d4926b03b2081c24585cd0d3e118c308826b02a2004ca6085031bee196c09692511c4a031456a4351aa1e0e74237865b03fe09ac10381e902a204b492881d900ee003c3b58775041e0e6c1a88abf1016122c22785cd024e249c1c782eb0d56092c56688031d761f647738bb91ed63dd472b87af1d090d463b5839f11a24ac40968775073e23440a8800f041e0d4462d848a86a301dc186880b114e09ec7128e1d0e7a38aa135c4db001d04b60968eb2815f0eec057826a825b04b40a8c367001d04b60078e331bfe3a3c98487cd118a134c0078ea92a2e136475b40c59bf20bcc70789131c5501de00787750ec601dc215842d2a0101de3ba800f0ec601dc21a950080ef083c3ba848b001e10e452f800f00020b32007c15100ee0314710839b001e3a0414b8f2a801f003c06281511d5a56647bf951d2a923c42062c39b018a28cc0968077001e0c346ff827d07ca3892096c0c500ee0e6c71782971be5031674b81510e4a5e8c0074077801e00e40a8830d073e0e6c7a180771c962a347198e2f1ca6396c71d842305de13acb5b8e3f02f21b8450a4077825a03b400781511e86134403b80c4825b003c0a88f4309a201d41d38077861a09fc21185c100a600e41db823d073e0e6c23b8eb31d1e5884056851b0caa149444c88650dc205e403b812d06a20c1c72f44d1861a3ab413d97a2818b01d40078423018911de23b830c874f0c3412a83a107360ffa1c8c5a109a10a5e0cc800a84930e6c5194151801e09242d78045052e05441c883a7157e093c40188631e5e4acc71f43e58b5e0114127880310c64aca1d3c3a10736018c1604391873e0c1c4ed805b2a1d05460a882968493092468782968627186438e4249852e003c7198dc3007e3a3c12494e50b563782124c03f061a0e746ff8e8f1d6e014c05694e5060a1f0c74982491d490a5e007839f131e0a5c468867f2a1e196c79788eb1dcd0a5e007898f052e018ca87865b06263a3c4758eb28627003c4c7839f06260e4430c8ad505d60f94386856e8723399cacc8efe86273e0cacc8e84852f003c4c78e2f052e0c4c1c8865b29f90e46186839104f63a3c30a8eb28723381c30a8e2486270a5c55f8e2f001e0e7c1cd870d069e0bac7458dc2852f1de43b985dd061a0e741c8839f07420e6c386834f070e0e2414b8c9518ce330463e8c87182e089406783a702ee06ac42a831303ed0a5e186839d07220e7c1d0839b0f3e31e464b8c0918ca320436387170efa1bbc3f188dd052e518a3cfc2252c9e31fc9d98c068ef30c3412a805929f91dce2ee839f07361dcc02d8b1316221c344768b1e8ee70e7c1cd95248cff018c97144f192061ea21eac5cf12d104860318a75136e0f5420f803f00c603b43d681210cfe11d40ac43d580c626dc076914314ea00fc8e183d529c9) (q (ReplayFast.packedGroup 6 0x4c28094c08feb1fd464c46f1a09e3f1c8af80f70cc6362c15e8b648a3f1bc49f3851e904f3f1c212915e8feb1094331902111fa40923eac4d912d6134c26184db0f8610949239241249a12ec88147c3a0463ed481884bb20511d364f083568e13463c90c91412d363ffa31cc4850a0225622fac5cb0555170ebb384848a2f106c91d40cb8f961f640eb80ca8a130d9441343cd8d4209da1c8c46d043d0b1e28b9294835f58e43a6408fa43212ec8a2407990c61d0a02ad039214206bc87180551f4e439403c90dd00920c3486f808f0bea42d20d7c0551f4e01e41b390dc80ab439485085a9035e438c07b803300ea01e486e90c71b6202b498491ab2b3a0d6434e87cd052609ec46290b5252a4f24996865b003e01b42ea8261146201520d7d0e50d12428203cd0e5058e0f1c33190e3035e3e9c03c90a0835f06bc163866321c6196c208841312f6183428490de835f428468a90c72142520c42f928b05d60b1c33190e30cb60f1c0d78ad70e621c049bb42c7a07243941e390a1058e43941c890e3007e0f3438e8619218d0f3620884131226437a1c8d0e50722217c94583f7218d0d7e15396ee80f3439403c90dd058f3a2c0d790c680f3437401c807500f2196c15e80590cd2199c0ec90e50b9e111421086110e3901e62d890dd0b5e00e41db9039218e439405683e504f642d40e78411079a3454630885b00f2499425594d302060d641638a3121a108ee2d48708835f09e485090dd008a1f6c161874310ca217c3e6928b15ae1cf4526903880ab09e42d682c31f4e1f5405682790b5a3e9c46c90dd01ee00f411d8e6d04f60a0485a90e312da437c1dc805521ca1864952932127da1fbc3e187cd0d2e1ccc39c81af118a1fd41af92950c72170c42188ac92db2e14135496792b6380a4b1c7d709b6016218fc25711ce1d5c18f4939807e00e40228f8891f727247df400581ee16a4a0b92bb10060014a8248e5857a17fc2d98b0a912b10d402c485789aa02f20bfc07f042e214442a87e10f9e07dc7a3817e843f23ec4b38c47181a199415e8b0110ae2e7c03f821f278a1f8442895331129215e33288fb181a259c62386c5057a2c0442b8c2f02a2143461b485785761996625866509422c02332cc4b11f6259c62386c50dc230346688a2111ca215c4b186652f2e24e4580496789fe30dc24e89b9057a2c024b1c2b9185d24e602d8b9e91f7313447d89b90a1630da47dc8fb186e0af424e8b0091f723ec62287ed189923ee15e84971601233e2cc84d0912b0aec617467b8f1219ea3b9d703243d01ee39e807a8e9b45f413e91e68e9301543f7470f856609c2379c70f12c61b4c55746ef87560bec4df46bd857a076450646b98f0e1bba343c0372d2d1a0e2aa89a88977010425d455f8abe24e2315d055207e426c92884bb2121157e2a385431721151631484068977205440187d90ff622041798dd924fe1514942440f893a111a203c92f21aa0ffe7608b00879318a429c84bb0c550c161e4865e84d3135421d8c1109b21c042d886912a4e09a435e82eb057a177415d838708e60ffc6e58bf7060a5c8410d8b0087ff45047459200860b372cb328bf684d310ec3688793112904e640e884128760a8a08fd28f15ad03ae34183030e9a1d14122897301d6016c08f86b902721b744ad849312da1314302840682732984289411f8e9203ac15e8745023e16c41f688ce823f03ac00084110e9203b44b9868306061d14122837b05ce007c52a84290abe1ae427f840f10fa124c4b3877301b35b1c06c40eb8d060c0c1bd82e7003e00941c295a30e921d1408f813901d612a209cc30326d2047e341830306f60b9c1c2838d023e1a1c11b811f0d060c0c1bd82e7003e0e144b995a30bca13643a487450272045419692dd054e256a09cd3cf00b21db447d411f8d060c0c1bd82e7002e0c144b995a303fa047c93d850d0871047e3a481fd0d060c0c1bd82e7023e25ccad1874504d21db409c833684d30e143a684d90d060c0c1bd82e7002e26bc01292bd12e6568c122895b065a1ae413486f30906519c66183fe935f13643a6847292e70c0c1bd94d692db1d343a28a6092d32eac57f45258da614924b3c7490e8a091408a832d0cfe1ab24aec11525b90aa626c805881d71dcc15482c10c9603aa4adc7490e8a02d209cc1390d45252e90d914105de479236ad2190cc6485a04cc09906a90e561ca86d492630c8455744458b6211140fa49138b9a1b42384c0370e1124361f6860a9213075c46682f31219240e01f83cc9043208447345098a123272476c383058123765a484a11a6923462d888cf8e02181a082c989054e04123d8c73d0f6122fe7fb94ad1f7d22d655292b0915740ac8b387b9246904d6020813504a5220e2178435052e10ec02c4151844a054225ec02f097a24720c2c08503091c0e38185b311061e4c44cc60b112b1d141f648838e061832429d15d03ae429a3edc9fb0fb609e43fec2ed01411f6e17788ce8f5716a43d547b788fe44720d8cfb503623e6a3d5c5a5228d1ea619087288adb120c2f2418f840606442b6400f801e063a3d1c00f0f6d1e7e0078e888ef3003c5024775801e1eaa3b9c00f1515025600780948ed7003c6374099801e02623b1c00f1d3d1d2e0078e7a8e4b003c4d94707801e31ca37dc00f1ce11b3e0078c208d4b) (ReplayFast.packedGroup 6 0x46e4902930720e515ce49c936d227114d629a9139227e44b452383ce8a6b094c68a87fb23c21ef48ff44fb8b9e4cca197c42f2a9d02a60548fbe83bf18c403693c903be078e824911d05264514943881910c64acc89c836723563efa0efc5cf00da09dc19793c9054e077c2d882eb0e024d3433482ab0e8a18d20efc6310b9e01b413b832b0fb64ccc21580a909b64f2426b82b103be142c239808083bf0acc15887db09ae1834217946708e6360a058c1df03c602ca040c87f016202045d843eda6160fb2203c79113550f6e3b7886e85b319c40848534846b2b8458741ff857a09aa0b4c07302ab08040a8c073046a134c26d84c309b20034325848b040a07fc0aa92d30a721d943ad9763259e081405281fd03d20af40ec8e63139a138c15d81691b960ffc5498bf714ce21f4362815082d305a44f742d396e22d549d98afe82d32a4c0b4808314cd07fe00682350c96122cbc28073097216142be862503fe134430541ff89b201cc11a800d2f0a192c24584b90afa38dc1f384d30986081426d81fd03d21894958891913de16140718aab0f3627748d28a6680e708d415e81d909a6136c26184d9001a10dc21a83db0a161434039930f2f0a1c7ca01820503fa082c07187a503d20b4c25c8aab0b0a22d43cd891903fe262c1ab42d3a8060af40ec8aa5123901ce00684d90986134c11a8437086a13fc285850d07b60b6415e83f503b20acc15d88b5154a1d641b58c4f21aa14e448e9533040608144268073103a095445992d128e20ffc1698dae85b3142c11a82bd09b2136c2698437086a143445a82bb2536313c16c8eb50ec10b665438a35123224bc1c380f711f6244211ac00d046a37dc26c84db09a610dc21a82d919d50b9683d9079210212ec82442d99b06519c16c8d8328ce101c44d82e4880f519c47642e587fe0b041d5837d146a0b9407b88fa85b30b041d58a86846b134c26d800d00b6101c21b843509fe142c54282352ebe2fec66f82d9263e0ae4b138357270a214446f838925a2085c6e5878719a65aac2f5807d2bca1d5c36583d98e7a36fa16cca8519be4c7c02a8a8703ae28d211ac4d309b6101c21b8263086a130c00687670a7208d4b1b82d9150a337c02d8bfb263e01540998d07150e0e2442e42d989a6136c2038437001a08d4b1b84c30756098c3b38539150a142c02d962706ae0e243b0423589a6130c203843704c61d9c29c875f0eda136c542850b07b210d426c800d0cfa188c34f946725f6194c01382350ca2340c27d80ab05b224d227dc01d0ece1d7c3a7891903ff4b7490d921920f6485c7ff81ff231d101e15c84068017016c00544078986134c00682012c6e5d7c3b6875f0ece13ec32784db09b2101c37f8a33150a37a43ba44fb9cc6273413180150a721a7a257c2630a71101e3b6805b001a144caec96ed2cee54c4231408f811e485217fc76b052904de05a836508ed04362508dc8811f43940479220801b134c00640c3a8ae3f62006c8d909b6130c08684d9080e0034922924101860c3481140c3a2c20a048b085ad212200f487d81d705e620543308803001204da006c429001a1bc446c8571085204347ee87d51931003646c84db080e130c08684d909d20c3400680c3212e3e6c140862a8187136408684070852136c274830d11b200340618fb520620bcc085866f05fe1eba061c0c3249a13ec54288528187030c2bb9102818719bc08580c31ec9003682a90ad1f9a45b4085866f095e22243e6800d225113ee84d827903ae087a203c4c3021a10a426c909522ca492c91f866f09b6236487f924705e6042c20384e9095e2224402883d205210b490c440782160ef48b2803d0ae21bc48d38fd92052014c40a87fb0956477a086c42909b2130c26d84d311b2043410084fb1bee4b3c3cb858b0ae615c4289817924a237dc10092cf0f361e5c45a8aa50c3a1994203873d104e09e42d4810b0fea42647ce82f9084a53241758a2e8ccb37dc10092cf0f3619947ec887501ee2c5a43acfc9205621d47d8487d96ea12746c345739bee0804967879b116a2a9427485030c3a15cc413866522c63f24429c42501ee2d92413c4070e7a3a8c82b45739bee494430e8201259e1e6c45a8aa50ae6101c39e87f521323e742128a9321aa103a3fac2790b52196c0eb80f7058e3fba2b9cdf704024b3c3cd8797116a196c332857305d6282a2b9d38315aa2ee43fd8573110212bc08590cc8ccb3e5c84984250519162e21489ff0a061bc227dc42911b2162c27c84fb0a020c3415e8dc504024bec11a805b2eb65b1c4fc83548b170af4214820111b2134c26d84c309b215c43788de70b16103400983e70b36371417c82bd01da19949288fd903ae09e439e93ed13e5162e10092fb046a379c13182bd0af616142c3858b07ce21f400a8463014a1dd6669849b15251bc671b857b151d187615e88b516fa12746c74577884a15da086c8d909a6136c261842909b2244c086904f207a010418687f505023e52086c4d90852130c26d84d311b2244c3318ab5021a214c10f861d104e1bc230ecf810092019c3fc861d0eea27fa086c4d90986136c26988d912261a24086830d2041043626c84c309b6134c46c89130d12198c086830d2049043608688c5061a20144668fae9227457c84790f9247a242492148d9885216cc2e689cd0c16))) (q (ReplayFast.packedGroup 6 0x172c2e4895a8acb0e3cb6f8a7706b236c22b1c69b07910496092934f2e110576165815d21ad14ee26a830e8a6f51049e744fd91564922279cb71094236aa277c58d0dbe19fa07cc73d01f112f6183830909cd07ee32586bc831f07ec0c744b78b524a52104c23d041111663b2845887fb15ec1fe44b3931e18d20cfc603033d101e358840681d703ac34643a1808a1a1a10bc21707410b7601282dc8043007c01044af857a15ca145c57b0515022611f8088833306646204469878e196222cc75d0ef1115e3c88632888f05ac36d43fd8b0e0ff2207ce350815100e16a833087ff1624196813685eb113472641c1863628b20a6c1d91706113406483df08d1050e22692592e3a0814bb940c9889a070425b8e9907c211aa003c389000614fc003844d1252048ca0f87670ca612cc29d8a8f04c5001e15e853f02b205bc2a38521029a2a12001c40f0006032429f8563000e1c840a18249057a30dc15c9691071233ecadc81330c4201d46c38155896612ba014c0292289050e00182bd09de5cf400182bd093614fc20780c9000e087c0a18d3500b62fc43f0901f1b89050e24d8721057a5aa410080df028636ec25986dd2ed205d429c956d09fa4d940aa81f908ae100c25e86ad09ce011c0c9414380b60af424d8bf106a20e2453240c9800e000c15e80c9093658c2064c007174230da003c003057a5aa410080df081e14fc0de840108b2001cbaf87670192050a003c2010a7e103c00180df080208b40de800708b20af41ff96a705e90ffe29f8201081e000c06f840115220ffa200d26b0ece4f0a1ffc22d037a001c100845905eb3aac3f94143845a15746f34003881e080429f8df700061c8432594252562115c0ec86ad07e60992001c2011bee076420785630aca14fc001849d1b1e151c10f840110fa050c17a83e90576355c1d488510fc222346128d2707fe0cf41a28a2e87ff0b6c04093c485eb08040ec8df7037a192c24589a303fa039c0a5ceab03d1050e10081d91bee10040de864b02d2050c0a5843305e9052e10081d91bee10040b48143037a192c17a857b03b210040b48143037a15c42028059029607042b68d54829701d40de92d3029600547c0855d18ee5cfc11782db1a4e2a046ab414b929e3a620a1c64b0286052c3d28e792ec210cc20284591d55000e20783ff1bee0764100853f0802000a17ac2f5091510ce547857100b110060de864b132e12cc6ca85370eca1d6c22c97631d561004314976d001a207a001c87d0aca158c29f8df707fe103c0de82bb16ae0ea442887e116ca2c5c2198c770005103e2798447081e0af449744f38cfa0af42dd849b09e6370233ec5bb093a13cc5bb45bb9b1213ce2a1838d043d13be15c9690888f111c24d931c852b07ec1058294890f0eac83e43c9890e0f2473284ef25a23252277c2b9163e128415d8cbc87930f2465e849b19464eec65743c9879232ba243c487163e127465189c1195d121e15e8cbd093612546518cb50002379a1e4c2bd163e12749dd8ca28727121c9de4235846a2ef463642db85b60f24a38839325a22f4a1e4c00317f6000c6a4822d01be0f220bdc17b01350f260018bf1093604040008bdc87270ae40018d4885b7000c5f88bb107262fcc2f5838517a60e3410f83a105b62f7427f968717d90e4e2858bdd05b7000c5e4423985b61c9a001c2bb04720af4574849717d6192c40d8bd3270a0af4574878f092e2fac42888df0792000c34887ed17e613fc0928bec80070f245e992d10a7e4e1415e8ae90f1e125ca388bf502d24ecc42888df111a21341c9850b09fe2fcc5f68db90d8a595c39a86b90fee2efc2dd814d0d8a104427380bd094a015427784f300060584a8587d287930af433e8ae884731a7c15e8ae9093a2f7462b8bd3057a2ba45f9938510a2237c2ee896f0bf217fc378972125a20f24348853f04711bc65f9879307932f4c4b786b925a21b1429f9471115e2fb40de83c88d3f0af457486030cfb12745ee466f9962248c2a390d5043d0996132881a8ccb0804baf8df68cc31d944fe833506021a920cfc06311f1065626d80328317062c0ca80b2806724e49b68fc10066412a04ec50f131e18d4928843709b2067c33086ff2eb2024418686510916039c04e46618a1e25dc928419f931e18d40cf92508ca35d7c0ac46359a26412c01d90a28c634b446b1462b84020af42ee86032cca0fd2311cf8f00b23fdc32d8b851ff2104c7f0803f0626400a30ed3c92d7a19aa2ead4a1017602ca283c6d30a0d162e6fb9785135115ce326864b2ba113ee3c195352f590da6a2b96e50915003e190800e833f069453c4097857a5d5a048c1591705003e048819f04e20a9400780970f45099e2278266865f0da4155409f8b9a0cba04dc09b013d025e0488097037d0fae2508da88493016c5ee41df8d821c4c349877d0fee52aa0b6c5a9240901b631883eb0b9e01b413b816d0ae60cac9e482b10566077c285830f0ee105b62b9806d27920acc27d85d502da25dc026416d848618c403681df04924f2415982b10b9e09dc0b6832b0ae60fac187832f1cf22cea1f5c5b100da1c041f545738b9e01b49e482b311a2173c03693c9056609dc1958311052613ec21581df0c620cbc26d85750ae6131c29a84112b2a544cb29898514264c1c8dc91b1105246fa2bbc1e31a2a) (q (ReplayFast.packedGroup 6 0x122c9e4932d003e0b9c0b88683268d032e1c4860d01961e441c2837b0b66173c1c681a31bd25cc439082b104764e5c1e6801f046e065c2b0423b8c1a01b43308e6104c1068e1c4860d01961e443a3823b0562068a11dd25b0ba6112a0d1c3890c1a294c065417180da0cd2065c57f0f224f249969367003e0aa200dc6d32659005e1c48411002e173c00d866705761e4c15993cd28ae032c9aa85b32e8a4cb49e48171003e0074343837b071a177423b823b147202d419a86bf268e1554230839119e6085caac40b586520d5c05a81a30e421a8211dc2c9058a2862065c01705664cb415e81d90a49006e15e81d900364e8c32380ca82074f24343801d0115005e15e81d90cce233c15e8411002e08ec2d98059143e2394333810303b216843c982691356140c25f4269802e08ec2d980591a1e1044333810309ce0e243338655002e08ec2d988e50822199c15e81d90b4215ec02c82bd0822287c13482a986f60b9a134d35113ed08ee20880170cce040c3c9890d0c16173411d874708e611bc26d83670e421d94ba282bd03b216841c484c304d211941828025026e580a134c60b0b9a0af40ec8cef2ec6258c289423b8822182c2e68793121a1c84ba28667057a07642d0845d0b15040e3c985b10196226206bc2690551032e15e81d90b32035a00bc1030196104433382bd03b21974ba287930476134c4e685b30e9e005c1d5899507123962145cded097212a211dc23b0206032c1c484110cce0af40ec865d0caa172c26b8747075614fc9e397450ade1d3436e832503460a2cb018a3c851711646f697148477040c06584110cce0af40ec865d2e8a16843c9874f0e420eac11d824f860e0b1211dc667057a104411d85cd09ce13dc49d97148477104410089830b15040e06584110cce0af40ec865d2e8a16843c985b1088a0fcc2e6845d0cce1044ba282bd03b211142e685b10b860802065c41127f61c0c33382bd03b219743c9841127f616cc48687230aaa11bc3b2860b024e0d9cba285a10cb61cc41d582fd24a20e241a7859506ae1af40b5828b02f2040c01281a310561c9411d8a450ad6230c127841b1f123f240658f9e849f455485280cb209908ee398823b049e145c2c7841b21e9163e470858f247e075c848424f8362408c7da8d1b206108ee92887310b5215ac45d88c3118a2014129824f04763a7435682f3019640aa356cfab1f421ab47d1423b8e6215ac462880511861f2c11d8083127e1b6c20d8543233e42e468d919c8db745dc98490608d7b4af42ca42fd85fa0c1c72c401b80364e8a2d0c5870b1a15fc2d095268d2f0fa473543c18a8e0f043a092930d2e0222352c30912b60e3a17ec2fd0d4901ce1e980728d771c2c1d646b98d42331a1d9c3b3046d1ace24d8a98801b144c006950c8d5309c4034836889e71e6c96743eb87d62dba09ac5af270604d440180090f964f8a275c3752c3d131e6dd84a116e912be67084a1164d0e7e4bb843b1061074e3cb8914829712bc2754051873e052c65f805103a60f242638c750d361acc1b78c84898f0e7c0a58cbf00a227a44f282eb144e0db4642439f80a2052c65f93b319250e4e2a08bf885bb0f4c2b94051982a014458e849d1942270467541fb90960e4a0a5c14b03a7014428585bc8297074c0a5850d1765052e028817903a60e341c4977502960e240bc838506ad052e02a93810295074e0288b1d093a3282028c05103a5052e28584ff079232dc02a84db293901460a58c1500a24ecc65f40518296305496885431972101c0a58c150a8632e43c783b50746014402d838918ea5dd41ab95b900aa01d426382630149052e656838d197e279c2ab80dd133e07ea06ec22d040a036c06e814a83f7279c96885411b8a03f465c41d38572324a091d5b502462dc427984971b3211341cf936282470af4091816e827f358c9c2884d108221449688003044605e43c386e10a260e1c68295451a621b7409f82c303a60af45b884971b32265c35483571b4e4b2c6a882dd28d607ea0e9c513155205bc2798a1701be5da40e9897e827f358c9c2885104461e1c68295451a621b740ba81790dc204fa356c3b91bf91a7eb458d0b1d791a36ba9819b030112be17084af0ec51a1ea2b82968cfb127424d8aee8cbf111ca58447b808e026c3cf8180810f016c015400f801e0694910400fa442003c655402b8b7a5d5c405400fa4423044926916d001e46bc13e86590822426c01e847b1006218ca7f84372465003e043827922da3044926800103b22b740bc800f01421a3c0848087005609e232cc5a92d9100e690b8fff241200e490045938162060227cd3470d76136426e82bd0b26016c3b6851309f2196201cc03910d51966b45865100aa5d7c32f8a85105d168e8248d1520e500ae2d1802a8af31c5c2bc410586421ca40824653809a0d6a31ace471a3d18cea5883ff088d1886350895c8b77196c1e98cf90ae616ec2508b1a8b7727041e984a115ea4fec59093d1087e4ef4448889f08a5162698c8893277915ce2a5945a82bf14fc15e82b902be4b44649415f893612542aa878b00b60ae4b1780ed0a7e152c0af85890ae64b446044589a5a2325a2b9c05b057258bc2a5853f076a32442b3889f11220e4a0afcca51816327c64581ad27fe19e49c288550fd6212cbd7815f277915b638086d11c06) (ReplayFast.packedGroup 6 0x14fc4e08a0a836b17cc4e085f3057a4a6c15d8c4f18920dac21d82b3071a297421b8411070e01d41bc847b0966123cbac83f5074a0b6c428884d15025ce41e58841158e054c0f681b5066a2f84161948f1aa5123e32d835f2c3a29d43d696e30e390ba62f788ee8343123c614411d8aaa0472048c2e90342024418787db0ee1068603296bb2eb61942048c2e900ca028c0d0847308da024417a844f0a06577c9fd857128ce4b742c382c10a120dbc1d8862085d318342ad85450ac2028c0488a1f00320644281856512e20b041b7837d0a6e0ba22b2c0910146287c2c3858d0afe2a3c4f1946705820dbc1be82e08ac304842adc5bd08e6577c0af4545861e15143ed8ddf2405151618787db1bbe1f6c74591428a2f190cb918f3b109a1714a57446b867a295a200c4350179099615e81d904c903ae2da80ea859f0acc38c42bf8aa61004ad7966b268a11ac22a851721aa0afc3b2875b1382151464d866b1826138c09382cf2bb115162a989c1029a154c300852589b611ca28bc553090b130c239446b8aa634e4261846a8803154c2268d39080211ac267834a82fb016c0ec864b24fa122c073817c881f15c414b431d96ce0c74592440d828a29fa1bfc4310852103c02c435d8cfa1f02117c01f0a02103210acb450a822cfa0e9cc590909052e0a584f72eb21404b15414b84020f7c64d82bd03a65d64552850f09a6136426188b506ba229c161851712d243545c0814b042a08bc1dd87832efe0ea20a5c2c3057a052c1dd836b0f060ea4426884106f24b2c246414b8f2e0dfc1b883430295145e15e93b307560eea27bc69f0a2e13dc29282bd1936221c34182648a4b08049fd816e8a2f080434f8517012214145c18a170a41145e34f82bd12d2577c10044f78d3e13dc32d8b830572196c9d98d5889ef4ecc2a384f71706145615c8d2889ef0af415d83ba89df2bfc5aa8b710b122daa257c5ad0cb11226a3386a888f329b44858c2c88b32d1c5b78b3716a259c45b8417b809205ea225c2b9057a0614b48400b8016355c0c2c00325a1002e15e800b258a002c15e839f01da080423a963700661b64bad8dc50a7a0a6c37e8ffa8017002c34f82bd2d4e5a4410080df24d6193c2e8867500b60b6c15e8a5b0a2601d41af8a812af6126c69a400b8402122415e805b2d224e1442887e104021a7c16d80ed0016379ca2b821f1b8a59fc17c8fdd12be06143da444582e2451221cc5870b9e49821f9cbc719e10f9e48188db1f1d09a68018ff704d23e3a1e6c2eb205a3e6480e887b1f9501beba2812700dd0e8628a891f0a8630621c8d0550502425a1a7c55b22050cce16d8133043d0bf62f485ed07910b5e2ba80d30d5d0b3e3b48512859320249b742c58b664d5215bc5b30c15045e1d582fb064226241a6932d2dca5d6408b413f815a5054943412382f21b84968813f0a7e000c0918a9c8553126c605425f89ae01520e4ca1f08723de40e4423b8742094a00ac01d002a026a10dc565053508265a1953b2a65078e03f83c883bf2cec5818aeb026601520d1c22504362c22069c4d501a6136423940d78c4a19a4155832d09dd034e06987010ada0c2406b860c82fb05043eb40d781a61b442e780d681a705f438085b101a60af40d140d382fa0e1406941a391a257bc2e5895a81a70764069843b034605f421787010b621a442ee81e304122344af7830b041a360c2e581de841310ec21a888300b2313c036862b18a225820f1c2db155a078c03f83a72cca0f220f1cb7b2cca2d5a0bec4d50e021314069843b085e10d40be865b057a17e44418059156a0fd494d825503c6143416d41e38b621a442ee81a30dda01fc47193b9114a2d24a3a81e282fb034c21787010b6217749a6830b059e143426e82db01d60ccc0be945f19d6360c46e878728ce49c412b84ae82fb1c042d895ef01a610ec21786910bba5d7cb1a81a300aa05f4b3282b92c4d078e5ba81e30d8a15143e441e396fa24bc111863e83bf519c16084850f2a11720d1ce0d034608ec20890030e0210d42178ff71ff2169c12f885b10be219c94581e31fa601641f8847508f23f8430c85290412077cb1a41e38346173c0f188d084d321247f0425f92063e3a11dc5b10e02136469641a389b2068c11d83d31fed08ee1e38ab683c705a431141a38b621c04696418989be3e3c0d1846703123e3c2d9825f12f9068e2d983e704be06262648ffc82e3400c340919282db16bc0b640cb8b9e182c05ac0cb070a0e2415b80cb02e24cb49e4838507120dec1c6805b068a0b043c98667016905c61c480cb070a15fc2be8171048617ec96d417181960acc96240cb80da0e141c480cb0bfe05c40d193c900d206242c941a386f615fc1c481711caa032c2ff84110e62068c2d981e31a2a4784903839f05ad068e0d184d702e1068e2d9837b0afe0e240b88e55154e0f1401f80cb082201b42cd8731268e252c19a83cf128a218493c88b10c32078c8e387b1236105c62d9859b0b9e1cc402a8171047609dc25982a703461f6c196865503c60bcc9109081238e486c0eb83228347068c0b8423b82e209b41c4837b003e0b843ed81a38526032c20885b30aed05c602a80cb0afe0e241bd85b30b361c649e4932d003e0c4417381710fb64d1c0218411098214d2065c38906f615fc2e780cb057a27745c282b30cce))))) (q (q (q (ReplayFast.packedGroup 6 0x64c5f48d051886358c6d0878b2c51064e02d962f057a001c3bf81930752215445282bd25a2114c0c28a9d05ea14820c9cc2d17a20fccafb419184aa016cb1782bd000e064cb488c2d1ac634fc6ac82f50f1606446ae889f12f1064e12a82bd000e1e341d48855109a22944208193057a35440b792cb1b1e0bd4a3d4193857a001c0c88453185506464208717292204e460d408d8002023420f95ac811b00040774005800222fc4a680050119058600080ed0db211120abc0012cee0cda0a5d6c701a623dc802414385f61ea2051c00101450116022873d0235006e00d83d482470edc9ac89028223034c52e410f817a144a07dc16b00623142066c0cd16e1039e3c980e701f629743358aa50c92047410040fb844a03ec1d4885111be039c28185dd057a5184af2901081cf03ec1d1810f0e42140c0918793259e081c39197450bba196c550864b0b42050c2d981270916117410281fd01ce038c14c838913864b44088971f0d8a30ec6a58deb1b35050e3c992cf040e1c8439187652e8a050c2aa828a82871e4c96780d30712067427380cb0d79048e3c992cf040e5d143258143091607f410584b902961554091414b86ce069a0a1c1270b9a10ca091c4730309043e3c992cf01a60ed43a740fb8f26196c55080fb0c96233c96740fb8cb62a8410080fb0bfa17dc2cc85ab04021db408e40fb857a052c1bd848c819b033428780cd0f2e3294112865b15420af45f4807f1b1e221c32592cf0bba17f4477825501f651ac31c844f08a21444271825d12e235e44f640fb819a1e5c6c782bd110e4b3c2fb864b01f6152c0a140fb988608941d48855114a25e46d340cd844a0ea442a88a51b1e03346d6822501f60af4443970926c6113429f80e7040e5e14a138e2c81f7140c00840cd874618c46d38011153a140c008822b0cb62a846c785430a7e08941d488550f9e21444468dad194a0af46d086c52e3e221c2ee85e728d6192cb8c810f019a03ec09194431cf1048e2b89062819b03340f99522821f192ca35822b028a50fc3fc8e7900e249444f983231fb903ce0f980f32e7103c659b869b0c8a39244788b688183051c1d2822516dd00461d18dad02462fa2003c0f1187e08740608007070a0df46d5810f1a01001e00393990181001e0b080c10756055c00380f12e160044239837d09ca083c4a58d0082c3030400380f12e1600441d58157187e11cc0288a8714f60f6a0abc0c1057237da087c0071b46150438a850f2ae24e2207ec001142d03c61c180c1818203f40788d8a81fb357c6d58d8b000e368c008837911ea353a078c0071b4636ac6af8011187e1cfc2c440c19abe001c1c6970b25a102be50b80c0802303f46d5801100b600045f280af1abe06442ab80c1845a064a057c2b9002337dc5b6822701fa36ac29f80071b46155c61f80111abe24b42c480bf0cf213ec30b85a5092e4a6443b8448802303f46d58557187e001c6d181ad055e26b407e8dab16da155c61f80f1018202fc24b822719ae114c1cc80071b46155c61f81ad01fa36ac3c0853f153e2a8c44f88a1103a22443d988c7277a59cc087801102c2055c6ce850317c900460578011294621e447484490c820a8207ec5550a7e14546fb4007836a2db415c8d5f01fa001c6d54155889a376c49440fd96da016c5f281911542000450b8184800f0ae46af8aa125a2061400380fd1a0230fc02d8be50e421534000835102aa36720dac0ed1e9e152c0a6419184421e0c1d48855114a114c61f417b9f1e412482d969b20fd05c61e98c1e82b30e447cd40ff800203fa090c15f0da903fe039843c8123166c00082bd01da16cc3068411129a22fc046800502e1023688681d5227101de02a82bd10e5019e00e8c1e80c71044225400182f6000402d895300ee018c04686ff0ca2019c090809b038211cca35815e811b00044a9817b00b60ac40ac82f12dea5bfc00a80ff00ee018c15e85132af606d434f8191011a080c12c8090836b05ec000895300ee0af49378121012207020c8c00112a60ac40ac82f100b6144cabd817b00c60af434f8651011a1db4520417b80b600044a980ff00ee018c186817b040619443b686ff2bb101de00082b109b2254c15e81b503da0b9c03b82f103210b9e02d82db00024e640318075057a048434f8d8b1aae5e5c11088510fc24f142808d8682435d6c09041ed89b22ada0c8c2bd00a2254c26c81910cc64814b2c9144836b136455b82b10002056417882bd19c606464a9806309b2480c090816daf46450a046ca4319c64642045c6f7057a11b4045808c823f2bfc2508c3e8237047c1e840318062155c018811b03220af40b682bd143e3de40da880b071a07b4b35846f114e0d9c2c084d91efa5d643b9869b28c107b60da822b028a0e1c15e81d906f20e342ae966b08e214cc9c384650b1a0b9c3ed851b29d906461c38557057a0c140b6c4730c960124b8c411b8a1a06d2018c1b50a1a080432582bd2e320af450f81b5032208043258f79045605141bc82bb02d20e1c0ec8031023615742f2853f09aa03a41468a3d0fb61b3c23b8abb0cd21a7a08dc1cb037a05a432d811b240a44e483991b902da0b1a08dc1690cb607b48e2914520fe05b408d41ed8c76184423196e2836b17cc1c382bd03b210c415d838d198631240da864b0fda122c10281fd0aba) (q (ReplayFast.packedGroup 6 0x2be1c4860480230af415c8d590a0a080407e93b31871000e0008de70572016c3c5801100060fcc02d82b917a200046f38c2d057a5a4413180a51aba150caf940038002098c6f38011000a181402d82b9069a3a34b3b9385109a2104001821f015e310c3c892f5187a1ac42aa93fb06f637a423783df18565d7c227842325960b0c51140af8002379c13182bd0e62029449292d0814b152c0aa400380224ecc002938510aa1fac3028003015e0294682837b19d902be02d8be906f62f3a052c35103e20294203837b1a9902966a88d8f1b421efc6d340038002098c02d80a51a0a000c5f440a5857200046f38263014a33ec97a89c2814b4e1442a884b0002098c02d80030492155497a846f17c610fc5394003a70a21543f581ab28a20d440f8853f000605542808d9a802300041588de701be0014175830706ea0e2492880110dc20cfc1b480a5270a214441c80af1a6232944f694890a023682057d385109a207405789a5134e306c6058c27185618f412b92e70e2e04e414f80d101aa0b2c1cd94cf206902be9c2884f118e2134420881d10a220e43c580ed0a8e02bc6648c831a4218f412b92e7259a0a7c0f7875327fe36c45ce40af81da5a3c0bb87170af24f7c94994b90f8e5392052c00500220cfc1c4837505621e2c15c8ccb160e358c6918d3f0c7a1c5c41f85011ab5015e1f0804c802300041c483750562016c15c8de72c5e098c54980a500220bd46168bd11996358c6ae8d611a7e0e6431e868b0d8a015a008c05b00224b4429f815503850296002805b0dde144a048c0b720ed022e1d0891f197501f615e85692db901de24d8c6c80c70af445e844d02dd00e60398ad0800b000415e82b9000a104401c860d0f765d6cb6382b900c6001201cc07d09b2000401c807d057a01dc135975b0572001420886ff011602bc4a4846708ae5b1c02886b30da9022e00082b9000a01f415e807704d65d6cb63856880ef01f4000803905720014208805b057a03b43dd85b30b06147406996fd1b660d845ef8085200a062422f846f02de0e341c4879110561e9c03b407d807211cc15c800500c601f429e842108365d6c8fe407d857200140008a5b01a63fdc7df90052b32097a031c2bd009f126c02840398572018c002c04f02d200e403e80012cee098c158804f00b6001416d975b149e10f41fc81810a16173c10f805502660482002c0050115013e01c83d3009d022e00080ed1f1e41fc824968520b5013e00082b104c659dc01c804f07f2293c002829b1299013e01c804f00020ac415e80912eb6293c21e801d011633f2027c2b1007202bc1e9804f0d520246000807d014a03b40c9404f807201f400093d1089e0f4c23980af01be0ac402d80ed0a160244121975b149e0ff44c8804f0302135409080550aea23ec064846911fe219409987cd018e42041799048819344e4179920681230004b3b833102ae091436b800100fa029407680330436024406c407d80fa03240528039070e058615e931f2c4e016c5fd82210d4e0ea442888df19a6142c27f96350bd657947e240c985d600e4000816102e210f4bad80c882e300e40b082b100fa0bac15e80c927920074045830b02e105861e9803880fb029401c82bd0a161e7403e800101be0bac1e993d108e6135c26a830f048a0ff40908a070b6e382c240825c82430af407686070b3605842d186e3024248120b0d11d1a2a46e2090c0ad0dc61a7489c40c9800203b4002817a80fb00e405282eb015e000406482b102d2299c568850b00b602bc15e8cd314ce0b6cb1785dd085e5d7c31b807d25a235b423e8d6680fb372c5fb807d2d561b2c36283d881930004b3b82bd24ea37c4bae852b13a2334c36a8435158902be0008de6814b00e49dd80390712029402d838d05b6087c0998055030200040b484d709ba4d1c1bd80af286e055c1588a4e815f00041588a4f000a0f12052c05b057a3434679850b05b628e443484ff1a1100e60008e8d015e000415882bd000e016c07680c90a2618342748121014a058406c975b00720efc2aa86a91d0500e600080ed150e00e20b0c4d30da9029600082632cee058429f82bd0c1a000402d84f92bb2130cbad80a52d8e18ba0b0c53f08e6000a090c001057a0324306805b0a263a341589677000e1e74090975b02c21b545498a9d08e60f7c1ca95d882c30efcac78765155d03260b0819101920004bad82bd01da048413581938066001410d894c82430af400380012d8e0c6c54c812081930004bad80c8832305840c882bd000e016c28088d503262ebc64581b3071256020c9c50100025d6c15e96c7053634dc13594c10b9a07cc20393fb003a118cb8a41618322000415882bd02c21ac43c88193036a075414d81f30cca5d7c1c493fb09b601da0f9c2bd2dfa00120eac2bd01da0c6cb078360836b000415e80ed0dfe5b1c1b04193a65a1bca0b0c19105620af40b08271265a09cc354801f0b0e05bc27b81930d6e136cae641618002016c076816115120a6c1c780052dbe29dc1ac86191282069e26d925082c30004064ce8d01da0bac0bd800500020af407684d309b605a4384805507be2a740eb80c90a41001600080ed05ae05840028a770dc62af20c8c001056259dc15e86d30ce606445a680b5839e034c05a419184c20b0c33982bd000e016c0c889990a02) (ReplayFast.packedGroup 6 0xb3600082cc87b3000454141bf800606fa083c003020d0f560008dfa87a3000420e4141800605021e2c001143d0186000806086d700041b543bf80022f321adc00306b50e8e0008b588333000c0cc43a1800239d21cdc0011cd10e56000877080bf000402f4391800237da1b4c0031cf10d860018a0c86a3000c3d243358002351a198c00115d50c6e00085bc85e300045db414f8002053a173c00115290b5e000880a859700043ac42c180020fd215fc001253502060008080857b00045f342b98002177a158c00319dd0aa60008d828543000459d429f80022c0a14cc001198509d60008cea84d700047bc42638002313a12ec003156509660018a3e849300044da424580022892121c0010c5908e60008942846f000c2ac423180061da2116c0030d5508960018628838b000c0e2422180025c5a10ec0011701086e0008b82841f0004a2f41ff80020b020fec001046d07d60008aee83e7000459941f180022d120f7c001166907660008b3c805f000c01741d580022c320e1c001162506d60008ae28367000c0fa41a780022cb20cac00115ed064e0008b2283230004593418980022ca20c0c00115e505c60008b5482df00045b8416180022c520afc00115cd055e0008b6482ab0004592415180022da209cc001171104a60008b5e824300045b9411780022dea080c001168103fe0008b7481fb00045b740ed80022caa072c0011661037e0008af881bb000457840db80022e5a06cc00115f903560008b0881a3000456f40c780022bea05bc001172502d60008b4e815f00045ca40ab80022cba052c00116f102360008ae480fb00045ad407780022d82031c0011609016e0008b56809f00045c5403580022d8a013c00116f900960008b8c8033000459f401180022bb2005c001171d00160008b5c80070764000c00b0032142c001822d000a0004b3b82631bce04041fc812901b603741d58eab098200444ec82fb13a900664e080028017000c000844b1bce03f434c82bf0b2100263728ad68007001415e800314521c34962842f0822034c2ee805b057218141aa831105d6002c002830705f60b5c00480191a2a415c8229047006a40ca00cd04b211640ec83788d31c3d0026175800b0002001418382fb05ae00cc07680090032387c3fd880325fe1f2ca7291b321921ddc8e8401981da497488f912f229204241dc8748801303b4256941d0dc6345442d800922365364895400b80020b5c076800b00321b8c68a8fba803300040768fc1201a1ed47f1400b80023e4468a8f888007000c002805b01c9000e0009677000a009417d83ab0032344449a800b000201dc01282eb01da000c4af808d016e0be434e80ad2cfd002e02780270006002c15e800500021aec1d5826309a605a434c80b700fa02940318d592766148203ec005004a1c440008375056259dc17d80191a220c1c928800b057a1c1c06a8fd90e7a11042f68634809f009c001800105620af452494571fba013a013c00500020094b3b82fb003234441d589348033009400c807700e6009a03bd75b018d009e0028001060e016c131967705f628441d583550652090caec827500e2102c26980d08033001402d80250dde144c07f84290822001402d800107560d54b3b895100322554013802508e6057c00082d705d603b47ee82f913e61b8c056869d2d61009e00283ab0016058200cc005004a16dc000967705f60ce43b6873b12920064013845b1445006600280250b6e000417d967706721db439d894908220eac005826300ee0294705844f14a2006496889ce80ef001401285b70756002c533800500160004b3b82fb0672098c1d58307009a0b5c15e80ed00323f7417c89f3005e1f94669821f0dc61fa448b86632455009600080050016098cb3b805b0756276c1c780ab136208e41588077018e16dca2b8a01004a124c2e34025801600141d5838f06b2009415880c728ae02d4285807c80ef001400583ab071e0d6401282b109b601dc08b80b5015e10a405bc2bd00a2126c00140b5800202dc7ee40af8002001402d89db0756002c1c780ab09b601dc1588117004a098c11c83592cee26c40578db30a16000c52480b7057a0f7c6e240af86b2142c000800300fa02dc5244077800a00041d580ab00b6276c369800b04c659dc19c961f2eb61d9cbaf850b00020af40018e9510b10096000819524a1002e000800500b602bc1c489db001603643588025034e01da012c001015e59dc35897310e4237a436989b10f220dec15e860f03fe02d4baf8665067211bc23b8025120101de057850b071203640028001015e016c4ed86d309b6002c6f49677057a000c03b83391d2a5d6cbaf885880ef000c1c480d9000a000426d800b06f60ac415e8117257a037c7ee896b00a20aa43e18077084a1ad488181d7248d037e00282b1022e000c39882bd0e22035402740d9801602bc239850b0895002e05780050e1a134c00540d5800203b44f993ed05f1002e057800500b60e244ed86d30caa0ae415882bd018e24f4236850b00150346002975f113a12f40a883e1141902be0578004818f000434f843d00070af40018006816f00040768230802302ac00240038572016c15e800317be3564110878d275621544528495002205bc1c68c39016e36444bc88691b26101c6cb40b7857a00440b780050a02))) (q (ReplayFast.packedGroup 6 0x76e21b84d900920d9c5258773005506ae34c8168810f021c091412d85e60152043c43706ce01240518a4b0f5a021a091cf8f20063efc2d48fe103563ffc01e812300aa075c09682c708be198c80280d32001048e09184db1fed06ae0918ff709be048c7fb84e11f1e048c7fb90031f7e23ec18a8ffb08ce05a2091d003078e048c80280d31fee3efc17b89a12f45048e17f8fe11fee3e3c25380ad0c3208fc2d392b3175a1e84134941910b6217c10c81ab24ca4a2c0ed92870a521f9c067863d0efe512c40e94af0ce20a8c2e2849f02450bfe7fb95991f7d0bde12a8ff70b4e3e3c17b865b05fe1774069806d0b9e40144ee959900aa3f841f28287101a207403c82930c7a07fc9e488e7068a104437143458c1a0df4287859280f34a1c03c881885ff198c80040a985d6395405442f79f1e3fdc4ce8fe083df05a402c405b80b6105c02d89c700420e820a7c1ef029e125c67a414f8042053c678428b829e33c40f78497094233d40108cf684cf50c4628422b81b2127424b84a1185a30c40108c3484431ac43c88550840f571402c40df8a160e241c28207071a1ac406f82212e6214fc11542218e4208842a1822ba5a2053a06fc49d01bd088624e8018840f0e343588791146e307429f85430e9e1c8467f41e982d614da092c787024907862698856829b15f40f0400f801e40c2086c14d0721009e08680268333066421541e18b1a099a0ddc50d03d102561c6841100820e1c0d281bb03c2143c26c81e90f3a0e5410d814504560d2c208838700823a5404a8657089107a602092c483c306ec208804108e60e420ddc4110082155c1c841b9863601061c380410a9e06dc10081a50a1e01040f081450456072c281888503821f1426a8169098206e432d899324a2108c19082f91fba0b1c4f941b9ae8a0a2c10341b78aae0102078d30f060a0ff41dd821d1562116a020c2b3028a0aec519822b03d206dc0d4966b06960e341c381b90376196c0e583c3068a010416182ff064228c4336925101e227cc17c8fdd0e220b1a078c3c901e2140c11040f185ee051c42688410802523c0788c6a880332249658cba85ef12740e140f18d362144426884f1066237c42088c705ee54fc4c386ed291e19643618425139602247f74041880208041e189d3068a051415d8a332cd60e341c381b908e6136455283fd060a0eec22d92e101e20104b2b850309d910061e1814506960e1c0dc864b09160d14a2b8c0f259d0f0e15d83c2837319a40dd822b028a0e340f4834b2cd606e41f6870d2e8a0adc239820108c65d820ddc145045606ec0f443d787fa0c1434d845a874f126c1d343cb9c020fe209bc3b1026d05b60b6920281230244834426f84de07fa1d3c49d01a90e4e3648170865f496c24442e387ae0132170c43b1129093e19e80fa849b07ec479401f85c20b8c00f956a8283485c90f8055242612ec8a141198732033c3e840f391d602ee4dd911c8097196c90291b914ea44e4535907280431434010818d110500860398020805f196c8148fc917723fa2010c7ed09fe00842df810e804313fc279836b0c9619ac3bd8aa5103600bc3f68021098a135402a847305b604640a0866f00fe012c0188bf701e602ea025c41118ba3e3c8018ff7052609347f04021804213fc025946b0c962a9449084f306d619ac3bd881b2b164b44240807508da10fc9be81e3278a2f5c5cd8bdb011a283c1c941e39af630cc6ba8a0f0acd012e325866b0ef613cc40d87ed06d60b6c08c853f0282078c9278bf7009600c47af41e390a2215445281e31b7a36fc654895700fe087c018852c83c71f841e581e32789050608b80ff00b60f2ca024119a5a2159c6b68d6701c70f2c45140bb843e2fdc0eb8eae80970b6c6b683a72822359a010c64b0042026c240402f8c960084200802f008e012c23d402f849e0cbc3cd87930eb6192c010802f01c65d843258021065e1d6c3c9879b049e00bc07180bb0c2900be0a28947005e050408c961e849f10043258021049e136c240c64b004211ee02c82b3149d1006197879b0fda0c1c6e9432f8c9601c4335426381a602f2127c0470135065e35f82aa831b034c200407181a6136c06680bd1a1e136c02c8255019a220c15d860300e217741b5805f8256135c27f847305b6098c15f82c100be1e2403f88ee819b0aec12780cc81c32fa4652807f02dd033668784db00e2034c32d84d708e602040199003200a3fdc0668ffe80e3343c26d819d031a065c02c85cf08f6393414b8687110603a4219807124b6038436e928d02820cba23dc4db08f511f623685d50a5d11ee26b850d08e60802153c2a703fd010634d87f08013010400440cd8e7a27aa000c001019903c600080f081830004060411f8002047a23bc001158d0856000821488d30004277445980021162232c00112d101be00088f88007000c037445d800212321aec00106b90c76000831c88b7000445341a38002068a0e4c00103910fae00083ea83bf00040ef4235800208d222bc00111ad112e00084c68893000430d43b380020eca222c0010cf900ae000802a829b00040a6442980021a32211c0030ca5107600085ba880f00042c543fd80025182133c00304cd0b4e00082d287f300042af43f58006233a182c00106090fce00088ec831f00040c743bb80020eea1edc003124d) (q (ReplayFast.packedGroup 6 0x30c05f846f08e6072c42688410eda1e5c10e8aab003a3ae417c96c71fba27cc1a684db013a3e0495196150671030e0ed81cb012e0eec3c182d70c9a1d9c0098797001a196c29f81e703ca154c04e86a3043a0be47ee89f30e2a4a4c16340bd8c921d9c3b680b9823a003204fc64d0c8e19243b38013012e00340fc8203040a11f4287809f071a03d41bd83db04420d3423397790df655342bf897c813f025c323800d013e0e3c0e395fd0d31027e1028203001a06f434282408027199c009401b80d2164a009c09707ea1bdc268823700261c340cf80590bfa136c2fb82250dee034c3cb800d0036263433f869880370c3c04f401389a217f42fb80970f2e006c159861d1266004c4be401b8bee17f426882250dee08dc38683f501722634159801a81731bdc3cb800d0cfe11b204fc7db0609025e3cb92cf0e1a1e5c00692cf033e17f42fb864b07ea13440838225012e11b402c844f052e0cbc4c6809f04c1025e2618797001a4b3c069819f0bfa17dc32583f5019a134408382250a1e1a641f08501089e1144207898d0a0e0d6c245822f09220c3c3ed823502450206006812708ce5e12018c65b05f23f744f98711014a39047cf400d84a20aec05e8031001a02041ab400d801a0e1c10f400d801a02f4040c797259e0a32006c00d010200c42df8096810311d4100400d81860aec006802105663372006c03106ae0bac5198081038205ec01883550a261b7400680b91c9a043a061c2db0576016c09081c105b60aec02d8121010200c41ab82eb06aa28cc05e80b902f6003406183cd022e17bc0ab40c38526033c061849d1b19030e05e81cb01721e246928eaf080e04ac0eb8aa507125d84061804d29de0d420bdc0bd017236146da85ef205a3e6480e83151f9504861cc8021024236d465380cf05a205fc0ad84ff1b5d02f60388169017a199c01880b9009a05ec203820112b25d840cc82050a0618e425a82bb06aa298c1ab417b84c600c205ec03101a602f410c40318576086427f825105b605ec018896100ea016c0f788b701fd07be12882db02f600c44b0807500b608640109385092e214494e8dae82f708640b481ef04a205ec2ee825902460b6c02d8021057e0b0403f93850f1e214446f84ff2bca03fa12cc0210c065702128c50d043108fe3258b850642122c102961e842f061402d40b98172008410c40b98402085c05c8309012d085e10c850d042e0054230861100ea086420880b905d6196c025803f0e3a34548a24217851e085c1708218842f0b3c05c82010bfe10d411f40b981720802104c5d72799051e32d907520fa148c82440b9828e09a4147814704d20acc15f80750822012401f80b90cb618442c2871d279a1eb205cc461062e02e412f414788220a4413485dd0bfe180c2fc889704a201d41b3803d057e0b0415983b7007e087c165866701a619a415582bb0aea1afc02d8217079e1e240a3820910b623bc428823d04b6095c40784770512096468a86112e9d094614882690c0610d410f80590bfe17e444b85dd05660aec06982ab04a2016c10b86bf065a01c43ed82ac852309a414882010bfe17e444b8031086a01640368c510c06177416d82bb0556016c35f955f05810a461348031051f0804159816918b909a613482bb06ae0a36285820084d31434100425f8bca0052128c273121e09c211fc0d3056601642e7932d12660aac1968071061d08660c282bb00b5076e0518041006102f61b380bc839f03bc04541a192c20eec22d83fd2c9e115c9d981a080031b9c0008d6283571e5c19f8aae821f55e4438810e83330d44bb0417b80420dfc21e40ef953a020c1fc40bf80821032052c6132611025e03980bc812335cc03b408787be06ca022cbb901dd00de02280d321024124091803720fe16a42d9816909b610d402a82f3010e09443fd87ff24ce4a2c83484b70a52196c39e81cf20f605ec23384990121021e82480d32102136c02a82f3086a048c01b829b14f6196c5dc9068808b034c840904920fe41cc83480450dea097c83d403f807e29f2025c1230056012401ed073073e034c90291390cb600f4064804a807b00f45dc91b88097343c02a4049824600ac02580870092028c90192050cc6001c6eb869e810f480c53a80510cc64812025c0492272012c83980870b72011c02a826b05664f342c28587183e11b423980a302f20f142268503097e13548ff88e1240d021e1af866b0f3616e402380550062087c5c281d70d3e0a32024d139138a480c0d592050cc6021c1af809720e600f40ed804900425d6433582c10ef61e6c5c285e300b625848fe953323720ee44288bb90112237c36086950dd501260d59139010e271490292030cc641cc01e81db043e029405f91b907ee18640cc8bb911764804175926503ae0a3c148804900a9076e83981cb058e46e2043d203240a104489c8a75010d06ae902809714ea41cc23991b9033344e401e92030cc612dc5dc88bb05d64994a69928706b20a4c0cc805509aa032204bd203240a44e420880878a3e41ca015c1230056021a024c29306b20662015c1ab03b60d9c015914302d2119c83e92171212136c02a402b83b610dc02483670cc60c340518a4b0336015410c800702d200c404b802b08ce11944db81d72e01086633181690832128c233918d04fa128c83a89072411) (ReplayFast.packedGroup 6 0xaec1aa81b7003a0bac16b8087087e119c226808b005e0114212909301ee0bc2022c00d0026006c15d8355036e322c60580010b12327a00ec01b0026003415d8355036e007200fc389001500760068c130026006c1aa801f001a11cc005801d08da0e241598013087e11a400086e70a7e25842ba82eb0cb60dd40228a7108f10116009865b07522154426884b1082011454d8d4d19aa369461e93df169615e428b8693011101162c493d31855010610e83bb0b12119201dc00d04e609c4197858500cd007e00583890036002c0098ccf0a060114ba295270dbe0aac1ba872e803b135405e401b80160bec005833d0026144c9918b850026002c19e851302ea0034235803a8017002c00e805680170acc00d800b003e0cac196801d00260034a2b958f00772ae4239401f80360074009928d0a25006e00e80a30016004c4428ad9024608d400f801b0fb60acc13985d712cd006e00e80130a26002c38781730035007e00e800b003e586c1b78379056607f42e0401d8016004c006801d110a0ca401d82c505560acc081403b8566007415d800d036e25840058013110a0c8412a9457154a00ec3bd8793071e08fcb0f872d07760b5c1fe820501e22a7407782e880772a9400e82bb0016515c00681b700262214190861d259e19ac08a80690c8e00ec1c7961f0e5a57f442e80f08077004c00e8aa5110a002c19480b8803b0aec1598081007600740058013001a025c02080d309ba136426a94ed1c061314967934108e24b742cf93be808300ec00e8097071e0acc00580810026003402082c50cce0334052810326822b32020c0970566002ca2b803b008102961ff8365120a2aba04bc081012e002c00980a50e8a032c45a40a58016003408a811d02224ac204bc555001902061598080803b00342ab801c8103002ca2b8793007619a4020c7bb0076004c0208123028e0de407d80f708b10106091814701ee0b4a01dc00b002600340ed83c5149600ec4b080810f260acca2b871908e61a7c29f85030081020600583c514d20acc319403b94d21e6c15a86328017020401d800b00b25b1c1e3804b09b2130c26984db028201541e882e48103002c01d80378026016409383c70cb6012c04b803701a6136c92882d708360204906913b241e23f4904409780b20f1c025865b2dbe0a6c06987ab014a29da01bc3c70096058407b80368077025c00580bf0a7e01d40258965007e0f1c15d801300760f2426a80c3098205b494b97a30bc2216c8a29147223a110c89f40bf80ea012c1e380bd88e6003201dc1db00ea002c32d8097136e1eb42148055007603cc025409786ce004c0ed80a30576258403a800b001a012c01f84730a7e140c64e93fb002e010696880be802f0d9c32d803d082646ec475920c80170aec02080d300261774442800d12fe06ec4b0800b0dce005c3c9837b117a140c4e1809701ce08ac6ad8d611aba04f469f409782e203f4b438150802f004c442800b008225fc0dd896102d61774006838f017a000404b8a0108da11cc21f844d0a7e005c35f86dd064a270c27581a9017e0304428885511be212c58c8d1d1b4902fe5048d5b024a358200bc013110a01044bf81bb02d60e3c50082aa80170104009888512fe06ec0b5800d002e0e3c5008097017a11b4239843f089a14fc3258017071e25842ee8013110a19a4155874b0d7e13ac0d4800b147255640a7400b92c21774005822b017e1274af88034817f127403b400b874a21544259559017e347424e800a817f127406d40bd802622144bf816b008206ec1c78a01013f17d415b4097802622144bf816b008206ec1c78a0112c217741dd83fd07ae1e241d4885111be065c37440578026498a020c01300ae010475a40578026221402b82bb12fd015e6678013110a00340b582bb14ba2a9419c80eb012e02fc2378057116a176c1c780bd120a0b7c325844f013e0da205fc0bf001903ae009888502d6297419c80eb012f025c00684730a7e333c01982bb0cb6067426a8a3701863f744f9806100620c4c17996b081874b446454097999e025c022c033001a196c239895f09aa0674b3f8e43100e56641798044812f025c0068057017f119c043c6990019015e009888502d6297419c80eb154a0aec667800d08de4ac41c78363120a0b7c05e84830316015c006846f089e192c1b08405010d02f616b83d700c1025e15d8013110a05ac667800d012e119c52e83390bb603ac5528013001a4ac449b838f120a0b7c1eb864b06d2053404fc3e30365025e6678013001a196c45c8a492f0a11bc2d483fd05ae138426f85ef05f227cc05289bd0609004e15d8012803b076c05f401380265d6404b801d05ad018668f8e450c69007600e82eb00260974324864701be025c3b3864d0356116c1dd822d18f63f7438882f90cb60c1c04e89f327660b1a00ec097077619343b380130f2e027c05e801d06b20de4b0f80c3014609ac03085e481870b5c32d80c305f23f744f98619264a4c8493288bb096e50a47e540c385ae19343b38255081624c43dd8a35024603dc18e401d812e0eec18280bd08b60b5c3c1924f109e231c04f87670026003432d838f0396076c0618473003a435426792bd099a0274766868f2ade059c3888281058e059200ec0bd0026025c16b83bb08b60e3c0ed800d013e1e0c927884f118e)))) (q (q (ReplayFast.packedGroup 6 0x1284009811101e20b7400c802d0a86270408e402d8222004c1e980c52f2210fc25080f105ba0064016889f11224f4c0f9837325a20a2a016c02d071a0472062c4a10026044407882dd003207c438a821503b21b143c289c125a2047414581fb018a0abc0c9414792e204ea08ac5ef02e902ee04d83cf22721ee48fe409b90ca217c402928b013614a490e847f2289026e3db91c280cb4a1c1be817c802b02ec1af8065086e05fc236850d053210b42188015029a189c226832f091602e49e6820b0af6161c5158381076204544fe8cc6802b05fc2868015086e02ec032809b06be11cc26b842d2bbe304c60f81470b0a0df41ba92dd13ba09dc1249779042614ea05dc411031a10dc21d86af02fe11cc26b84b3085a29d41e7885f251621943e68055136e1eb4286818f020602ec1fb94d5228604cc68a418f8822063421b843b0d5e05fc23984d7096610b453a83cf10be4a2c432880510b6219c02a87ad086211d40c784d50ee5063e46680bb07ee44541f89156831b014420e817e8317187c876417f8a1a03cc31380b9085a0df407980130316011c0bf418b8532063c1a8817f016208420bfc05502620cca0bec293017105be0b7817b8942001a0bac2fd00a1000600083ca82e70004153416d80020e4a0aec00104dd047e000811e800f0004003415980020d720a7c0010345052600083ea828f00040ef414180021aea09ec001089504ee000844880a30004028413980021112086c0010219009e0008026826300041f9412980020b32093c00107a904960008a7a824300041d1411d80020e6a088c0010729043e00083a6820f00041d6410380020cc2080c001063503f6000891a81f7000415c40f580021472079c001055103c600082a081df000414f40eb80020832073c00104e9038e000844081b7000411c40d780024b1206ac0010615033600095548197000410d40c38002083a05fc0010c1902f60008608817300040ff40b7800207d205ac001184502be0008cc4815700045dd40a58002300a04fc00119c9025e000813881230004094408b80020402044c00101a9021e0008c34810300045e140718002345a036c0011afd01a60008bfc80cf00045e5405f80022e9202cc0011af9015e0008ce6808b000405b4043800202d2020c001015d00f600080aa807700046ea403780022ffa018c001130100be0008bd8804b00046bb402380023382010c0011809007e0008d80803b00046ee401b8002009200bc0011a31004e0008334801b1434005c0010721000e000835d07a60b6a000c00d00024eec15d80010a1a003400080210a16002c239853f00064b44048400380020034005847303c2004c27f801718260054708877b001a000400584730a7e11b421f800312c2004c01092d12e12078c07185d8802f004c0008021040d004e000850d057600040c682b3001a0004005846d004213fc00181fd08e658bc30185dd0822004c02c8255007601b4278805f09aa130418885d50a5e015402180d70aea1f6c29a401388760002005c00107a60032001c00d13820006006801b0002005c0ed800308e601642e789dd00da1a12001c00b0002005c1c5866900260adc001837707d9000e000801d0b66005c009800d0aa659ac23784550a62144c1188002802f0aec159801f00260004ba2801b0046144c0b580170b660b145d440178026007c011851302f200340058389003600040698071061e0b54334974505d611cc60984c1131a0fb4155890d08660cb42cd8059096600f402a80171a2a4de489f40238002006c009800d2af61b7416281030555007e000801b003e0acc011932d014600da011c001003601c406980132a4e002c1598023078a5732011c001003617740058013001a4cb402c812702fa0682000c2bb00460f1c000801b0016004c0248389070e0104018802f05ae068426d8281084a21bc232404189a6008a018c01b00460f1c024800d00160e241c381cf08de41ec90b843f01ee109423440238002006c00582eb0cb60acc01d805900ea028c0a484b300963a2c8a19145083e0c4c88e40018036004c000957b170a04c400d80010a06028cabd800b02ea004c15d8b8507120e1c55c95d700462a7454380c28003006c02280bf008a003424280130036144c005968d029205acaf38a63000215c420180308003000400d87ba8003004c00d8513001605243eb83412d1a0114af3824f001a099452e8aa508de11cc00093cf0a7210fc1ef857105620102022c01b0016004c289814900aa093c00685550982152c26984d51326011415d812300b215c40be802300020b4c1dd8465043a03dc73f40458026006c289817900160bac03a872b00923a2c89f899b26f100c652e8824805f0034a1392ce803b004c04f401b8026006c15d8355034a002c1c48375001a004c00d82bb06aa06dc00e802f0bba0adc2d981270cd20fb40d0844d0b8500be005830724a20c2415d800d0026006c1aa81b712c205e4175802f00620eec1fe845b2a66214442a884d10721fac420804508ca115c22e871727be057402b8159199a0d3a02bc65b0e224a5446187d9027609e439e935a808b0aec006801300360d540db83fd0bde0682018c00b060e4944184800d0036007432d832f010e0be47ee89f30062018423385a5058e075c7ec402f8016494400680130036) (q (ReplayFast.packedGroup 6 0x17ac011863d0f0e0e64024806f0d8a53ccaf288c90fc61f24099812f11c61cdc44794850a3219dc2a484b080df004c25080510092126c03797091146237c37c869b00ee13fc1c2824480ef0e140b7406f80de0eac5f0406f8a7e04f49d0815080b313fc07f405181ce01442508051093610740b04057855e008a00bc38300de0dbc1c28799055e0ebcb6386b9002e142c0654017ad8e39342858016808f005409180f720fe41a430c84a100a2091c51a800920e5008e011804680a7004c099800d00a9008e0298022807b142c0034023807a008c250805680a7142c01e84a1093a001a01ec02301ca00f424d850b02a9008e03d8081010a020403d8053005e01dc01180590bd6004424a818913820b741fc87c90d8a020a029c07b010200bc03b802300b21e142f5838d00a6021c0088495031251740d3854312f206b43e4889f0ea61b1444892d701da149c21f83fb0169021e040807b010b128402c408180f61b84040801b00ed020604084a1009202043c285eb002249dc041c4ff01d902060558081010a177400a8082810b1e1c01e974909fe027a041c023015600f427f809f0d2e281a040c6e10036001a03ed0ab217e09ec7d9407b80da143c286801301720e141c1801b19b2336caf88c1a80ef05ec0aa406d86fa02e202dc16b001a0d042238a1d002a0f1402d8209026d016e1b781e880b300f403f80aa80a7065403f8b988093089c1118010804706442508022808f03c40ea4019a8ce04a2004c43501ae034c004908101a6035c0049147024a034c02382eb09b6035c261800904f20d9c0a592510496200c3e58019204a4c248ee401984961fec091919502160ef402984ab238d002609280d709b6034c261836709a60024b6f808e8013134c06b84db008e130c024836724a20bac004907b0b5a094c3ff928b100222c403d400981ae136c02a84d3024a035c26d80d30032011c261804906fa0d9c92882eb058624248e085ad04a6200c3e587fb24ca00245dc930729a6535404987330e720e6431e8177292207340e880cf108e211442181f7104622b40a988e7093e1afc19b83191a45012606b914509b60d9c928804705d601647c48f9f00921f7202cc0d7209216941b384db24a2035c02382eb024a016484f90a709a642a439e88c12a2d0166024805909a6457202cc3bd02160164886805301ee1fba02cc4d3224901262d2873d03ae03e41919122808f16cc05e80d709b6034c00c85870b92011c1b284d1017d011e2e582950871007e2f582bc801b135c26d8473001a136c2398047003e0fa409582db077e002c27f850b027a030c0ad92ad09e9011e26d8473001613fc26d8473028a04ac16d838306d6016c9c288510fc2060c0ad813c8067447c8a691510b3a412a00fc0470066007c02482af1c51012609d8047803e00cc02384d709b60e0c002847304520e9442887e1026204ac16d8e2302a602c407480f2808f005400984db09ae13fc285812308e60b6c073807f016d00ce00584d70a49007e28684db007e05140ce819b008e135c26e850f02f200cc0248731003d0126009816f021a2a74543856309f9011e287801a807f143c05f402592e2032a00fc6af0246007c05d88db2405007e04d81228037007c208801b0146023405780bf0272040404283ab2001007e208801b0146007c04680af017e258405c80052a660094428886d1f9604e406594670cf60fa4b329599084d006e00f8411007e02e400292d1093a126c08780cb0016150c9db801a807f10440808411009208cc00f808d015e0eac03a804b007e02fc8a1921d06fa0dbc00991c3008e487c34d811a808f004c03a804b078e02fc00583c51462379460980470391012620880bf07560abcb6394570f7500d61be8012805f020c0428010803f0e0c0468411017e02bc00f80a3004a3ad4091402582720214080401f839610440bc8145012a002c90e837920fa099c02a80750092450c5e0813524260bac95e8de4801f003c7da82f31f990016002850b022d001608b8121000a01b402d8035010e00941e982dd00b2150c04093fb003d0096002806d00b602441138121022e0374009850d005e01fc27f82dd0712009407e8596806b016c4e08116800b045c250807700fa016c09083d305ba270400280d90a8602049fd803480fb037425080770bd6045c009811900220e1c1c482e70f921b1427f807c8233143408bc16d093a05c424d8090822b4c1c8e64111870e004a078c4a100a1037602884a10385034635784d9081102de19980ff293a045a05ac4a52ec902be3708114811b126c24e804480e34514096922080330c3c3ed8012802f002c22680ca80230b6c008850b02b1004605b8071011a1e3400b80d10032004406e960103ba06042aa800308e501c603880190022005c2a180d080e30e140c0801700e2006400880d102b2142c06e808101170db400940818e2a09349944071836a0df4009801701a20e140c0801900221c6c0ac81fb11e64ca428580dc8033040c00c8158805b0e24009401985ba0b6a00bc2db13820562009c019005a1e1c07881110026022c11382dd138213fc00b80b500e206b44bc88a311522234057850d010102be045815b09ea04641f49467015d01be00a806e829b0054091411d8246031600a80a280330064016ca390a16044200cc11109fe) (ReplayFast.packedGroup 6 0x4db42ba82530ff64994009806d05263a2c007803b20e5009e007801300da0a4c0218050803b5b3c05c400f803a0eac05c800f01ae10bca3380f2801f0eac05c8293001e004c183800324a20c2402884af04a61fec932804f006e00c4013833f24b61a7c68a402780260c1c184800324a212bc12987fb24ca0eac05c8293004e00c201bc01d02d1003e175800d006e0024069800e806f0eac028804b2af20eac002801d0a1a0612007c3ab01720a4c00740218d1e198c766401d800600e49b68021003a1044028804505d6345401b80d30aea0104129404580420144024803d808a004a010c021007a049c1498051003a10441758d1500060c1c18480390aea08ec3fd92650e1a00c2027c003009d00f600e841100420bac68a8003060e0c241c38375071204ec92882e3052600e42ba82530ff6499401e805500a2132c018827b00a609b407580d5054a0eac08382430132071439740558a1a0072029c003014e4664943905c809f27cc7ee928705f10086027850b0039003e007802113e2059c347827905de01e481b404fa5de0072025c00f00063b3414081ea80730f4c00ec04b05d60074001837d01720a4c02880430012034c9b6857504a61fec9328e8b0071010e00180430245012e009801d00a20124022c00d008901260018281024500ae0178050803b035c09d8293000601241758387060e0c241c49251095e094c3fd9265003a00ac035804b0a02006a025cd1500620142015c293000600ac4ef8975250e222a015c2931a2a00c4a338750803b000c183925105d60c24257825310061f2c09d804b00d61404028801b000e04ec03583ab000a004442a884b00060c1c9288053028e195c0e9804f04aa119c015801c80a7102c28186ee809f05bc0a38c5f0cae074c17a833d087e0f6423493bd00fe2f8a025c13b28ce036a024c00d03da004c00780032ade3b341408050808b003c3ed80d31bc900ee8dc9287240900ae3318f9b036253547f6400f801e136400780450056004c26d80470006002401d82f300c2014201dc00900760142022c02b0026003c0068009000623ec038805505e64204344921e8057003c00482eb05f60df405c829300560144021c003146a0a0490e9307238500ee001803a8063000c01e8281006100ee03e82811c79003e00783010019003e007803b06060eac021850d2ae9010e01d83ab001e2adc10b403b8086003c069803b000628d40918281243a28ec8e1403b808600eca564043801e034c01b80508077003c069800314b5003e021803b05f6004c1d580450822012405c8293001e52b413d81050095012602284110091011601d80d70089012e0259035218201e4858404b85e6419c8d78a3b22f5003e05c8293001d011602280498076010c17d80130006011c024804b0502013a025d4ad0085012600189bd009252b2022c03b00860bec00980d70089003e001800f1d3a4acc42d9265250e3e8c1798fee808b011497684210095013e03e82f300c1012e00189bd2f460126030827d2b323e82021c03b00860142023c3ab05f60122021c3ab05f6004c021828104f602e40c58105008d01260b989890286171a023d19b05e642da022c0030829010e0018fa905e6403a020c7fb24ca00e201dc003007623ec02a807105e603248408a3b238d00f67c8900d250e3f8a01dc0130aea387c3fd880324ca218c3a18039a0e6481403291b8806f000c5c3402185e61ff2001c015020200540018021006e11cc0054037876a0012001c0c5034a00541e2803505d6031401b85dd04fa066c02a82f305da000c01c81af232900e6062803505d6000c00a83c500723cb499c4039818a0abc32f4037818a066c00a803505d6015417982ed006e479c06980a0806f01d402583c5006e03d49c94037a43e121c90e929106b21e848e14031a45e0454843402780363452010c3c7018a01d40d2804a803b0a1cb7c8011874a3e940a74003855e016a000c0b90006008c028802100020d1c1a18013002200f40668049005e061c3ef881d106a009cb04831f012d000600180010092014402280a50076144c03f93c50fc2228c06193bb00822fe400e4021800600040108045008e144a010c051023a00bc01e4011870a00843c08011019e01a4018834300ce095c0b186cd2c12208441b883b0eaa190c4638823093a0a7400380370782017a01bc9c105b5009e24e804280070004280808d09fe0522000c0270002056402380108003000c013815900220b6c01180cf0206000405c89c1277613fc2b9805f004201a401b95f1072e004c19d80668007000c013c00100a2009c2f780070276014406285dd007101064e08041009e151c1c282dd01f5013e16e80ee80830e1407140278172009c000804f070a01042a383830111013e028800100925c243e488a30d8e1b1446f8043012e1bb4027833b023a00bc27f8006809f004c34d83850081009e028807f02760472000c02307320124028863d00a6128400880b90942126c2f5837300b203ec013816f276a13fc02786c50f920dc4000405986e6128424d85eb00de016403197091146237c37c869b0115018e2a3806306f21efc000405980b2055a031c37900c5014e05c837d00a501be3c386c511921f8c39b87c880a71284008802300a2232c370806f06a6014c1c180c680df004c250801100a2))) (q (ReplayFast.packedGroup 5 0x6c00180068017003406b800a801b00340098009029a0044012800f14760062009c3ab001a004c0dd870d1d69004e006870d00260014006817d085e008c077802d276603ea006c015001a014402b801d00e6009a000c2930001000e0018028804f0a4c5684023a8ce008a012c0032271008600191428033000c824401180064512007c0032239003600a8411001601cc357800301720a4c8a2911d209244e4943881107cd002e00e8ccf0756000c00c800f003a0044175800d013a034438283790396002c01084e700664af4347803702cd008600780210072051c094401980420062005c55700150086287801d0022000c04a81b9000a02e4060802510a209540138c008023003c175800d002100662f8800e802300640108011003a009405c401180060954002805100564dc400840218062006401d86b1003a001c00782eb01720d340128321004100ee00e8019001e000c003816f0efe0bac1c783b3000a02e4028834d249e0094428885504aa0a941908327101e1fac14180b30e5a0f640d481cf28a20562018c00f05d600641ab4027820200c40034019801e0bac00680b9003a003c175925100320134495850f003600940b982a5008e0ca413684a9004e06fc352401981720074281806b003100e600182eb001a02e4aba80470526059cab7868f23560592019c0030066454a01bc84902c900761d5801c804f000c175816513e21a3c0b3802712061cc442d838f24ca561a013c9f10d1e4b1c0b3401d8a16003c009c2eb25b5003e21683ab00a2000c05c8293000a004c17d830907120e1c068801110a2203c01b801d001e1b8401382551fba0be44f98dd100c20e74943402780060014141802f07b24ecc070400f870e00140088851101e0c1c928830905f602e4149801b06aa0c4401c82551fba0be44f986ef250e01ac40980270592003a01cc003000e0a0c00f8284803b142c0018013071202e40a08411006e0e1c184830705f60a4c1aa8311003a3f7417c89f31ba201849438819102e4994431882d1176240c3bb81132a2e5ac485484c9214d00760018355000a0044428880f01720954152801d048602640ae82830072071411283dd009900e601c807f07f24b4201cc3ef25a100de0098387000a00444288309060e0bec05c833d0692006c2868503101e4944149806b004e00dc12a827f001e0be201bc003000e20e440782850bd6367c69740318bd60522007c003081245a489380ad001d009e00192511f120a0c7e68fbd1f3e3eec7e1823d00ba04241dc813e801f000c142916b226642ac89382d922ad000e028800f00060124175803c8007000c013800901a6) (q (ReplayFast.packedGroup 2 0xbc000801500fe006400786e300490056250815e802702a447d40118006002c08e801102fa00648d5800e800b000c006800b000a001e00d8007017e014408e801f0041001601a800501be000c00681112c5e004c003816f275621544528453023d004e0018051001600bc08e4003801a00fc005800d0a1e) (ReplayFast.packedGroup 1 0x5800d0006001c008805700160034002800300a2028c00b836f0012034c07a85750026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38761 : (runProg 6 (evenMask 217) (s38761,get4 s38761 0) p38761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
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
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h38 h40 h48 h84 h86 h88 h94 h106 h108 h112
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38761 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z6826 u28 28),(R u1 Z4 1)⟩,⟨(R u79 Z746 79),Z4332,(R Z7648 u28 28),(R u79 Z746 79)⟩,⟨Z1808,Z5050,Z1808,Z1808⟩,⟨Z2687,(R Z5964 u82 82),Z2687,Z2687⟩⟩,⟨⟨Z159,Z3697,(R (R Z6981 u28 28) u70 70),Z159⟩,⟨Z986,Z4530,Z986,Z986⟩,⟨Z2015,(R Z5247 u84 84),Z2015,Z2015⟩,⟨(R u113 Z2946 113),Z6158,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3885,Z7169,(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 Z1320 94),(R Z4759 u38 38),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5548,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3111 108),(R Z6348 u85 85),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4111,Z7326,(R Z587 u44 44)⟩,⟨(R u94 Z1539 94),Z4878,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2528 113),Z5751,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6708,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3539,Z6870,(R u65 Z26 65)⟩,⟨(R u15 Z764 15),Z4376,(R (R Z7687 u28 28) u118 118),(R u15 Z764 15)⟩,⟨(R u40 Z1831 40),Z5110,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2719 49),Z6018,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3759,(R (R Z7041 u28 28) u82 82),(R Z191 u84 84)⟩,⟨(R Z1153 u24 24),Z4578,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5274 u84 84),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R Z2989 u42 42),(R Z6200 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3984 u84 84),(R (R Z7194 u82 82) u85 85),(R u65 Z447 65)⟩,⟨Z1369,(R Z4783 u84 84),Z1369,Z1369⟩,⟨Z2312,Z5588,Z2312,Z2312⟩,⟨(R u127 Z3153 127),(R Z6464 u28 28),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4144,Z7376,(R u108 Z609 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4913,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z5778,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z6732,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R Z6900 u70 70),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4422,(R Z7840 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,Z5155,Z1885,Z1885⟩,⟨(R u63 Z2821 63),(R (R Z6056 u28 28) u70 70),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z258,Z3814,(R Z7066 u118 118),Z258⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4644,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5312 u84 84),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3019 63),Z6244,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z488,Z4032,(R (R Z7234 u28 28) u82 82),Z488⟩,⟨Z1426,Z4823,Z1426,Z1426⟩,⟨(R u48 Z2351 48),(R Z5654 u38 38),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3200 u30 30),Z6556,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4194 u84 84),(R (R Z7430 u28 28) u85 85),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4974,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z5808 u38 38),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,(R Z6754 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R Z6928 u70 70),(R u65 Z115 65)⟩,⟨Z934,Z4470,Z934,Z934⟩,⟨Z1920,Z5191,Z1920,Z1920⟩,⟨Z2870,(R Z6104 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R Z7114 u28 28),(R u79 Z340 79)⟩,⟨Z1282,Z4737,Z1282,Z1282⟩,⟨(R u106 Z2180 106),(R Z5478 u38 38),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3071,Z6292,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z530 15),Z4072,(R (R Z7281 u82 82) u118 118),(R u15 Z530 15)⟩,⟨(R Z1471 u30 30),Z4857,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5715,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z6620,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4232 u84 84),(R Z7568 u28 28),(R u94 Z707 94)⟩,⟨(R u106 Z1756 106),Z5015,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2655,Z5882,Z2655,Z2655⟩,⟨Z3434,(R (R Z6781 u28 28) u85 85),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z6844,(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z4346,(R Z7656 u28 28),(R u79 Z750 79)⟩,⟨Z1813,(R Z5062 u84 84),Z1813,Z1813⟩,⟨(R Z2696 u84 84),(R Z5972 u85 85),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z164,Z3706,(R (R Z6999 u70 70) u118 118),Z164⟩,⟨(R (R Z996 u24 24) u28 28),Z4544,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R Z2027 u104 104),(R Z5257 u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),Z6168,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3915,(R (R Z7173 u82 82) u85 85),(R u1 Z414 1)⟩,⟨(R u94 Z1327 94),Z4765,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u108 Z2278 108),(R Z5553 u38 38),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3115,Z6416,Z3115,Z3115⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4117,Z7331,(R (R Z591 u28 28) u44 44)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z4891,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2532 113),(R Z5756 u38 38),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R Z6714 u70 70) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,(R Z6879 u118 118),(R u65 Z30 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4388 u38 38),Z7740,(R u48 (R u15 Z768 15) 48)⟩,⟨(R u108 Z1846 108),Z5119,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2755,Z6025,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R Z7049 u82 82),(R u1 Z195 1)⟩,⟨(R u88 Z1165 88),Z4586,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2096,(R (R Z5279 u38 38) u84 84),Z2096,Z2096⟩,⟨(R u106 Z2994 106),(R Z6218 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z455,Z3996,(R (R (R Z7200 u82 82) u85 85) u118 118),Z455⟩,⟨Z1376,Z4805,Z1376,Z1376⟩,⟨(R Z2319 u47 47),Z5609,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3164 127),(R Z6480 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4152,Z7394,Z618⟩,⟨(R (R Z1630 u24 24) u30 30),Z4920,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2548 49),Z5786,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3323,Z6738,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R (R (R Z6905 u28 28) u70 70) u82 82),(R u65 Z65 65)⟩,⟨Z879,(R Z4434 u38 38),Z7850,Z879⟩,⟨(R Z1894 u38 38),(R Z5160 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6068 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3828,(R Z7072 u85 85),(R (R Z272 u22 22) u38 38)⟩,⟨Z1242,Z4684,Z1242,Z1242⟩,⟨(R u106 Z2167 106),Z5444,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3035 63),Z6256,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4044,(R Z7248 u82 82),(R u106 Z501 106)⟩,⟨Z1436,(R Z4829 u38 38),Z1436,Z1436⟩,⟨(R (R Z2373 u38 38) u42 42),Z5664,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u94 Z3216 94),(R Z6564 u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z669,(R Z4206 u84 84),(R Z7444 u85 85),Z669⟩,⟨(R (R Z1733 u38 38) u42 42),Z4981,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2621 113),(R Z5815 u38 38),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3376,(R Z6760 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R (R (R Z6934 u28 28) u70 70) u85 85),(R u65 Z126 65)⟩,⟨Z941,Z4510,Z941,Z941⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5222 u84 84),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u88 Z2903 88),(R Z6112 u85 85),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,Z7128,(R u79 Z346 79)⟩,⟨Z1287,(R Z4742 u38 38),Z1287,Z1287⟩,⟨Z2189,Z5509,Z2189,Z2189⟩,⟨(R Z3093 u28 28),(R (R Z6304 u28 28) u85 85),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z543 79),Z4079,(R (R Z7290 u82 82) u118 118),(R u79 Z543 79)⟩,⟨Z1492,Z4862,Z1492,Z1492⟩,⟨(R u49 Z2509 49),(R Z5720 u38 38),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),Z6664,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4243 u84 84),(R (R Z7576 u28 28) u118 118),(R Z719 u70 70)⟩,⟨Z1765,Z5020,Z1765,Z1765⟩,⟨Z2664,Z5918,Z2664,Z2664⟩,⟨Z3452,(R Z6789 u85 85),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z6848,(R u1 Z18 1)⟩,⟨(R u79 Z755 79),Z4360,(R Z7664 u28 28),(R u79 Z755 79)⟩,⟨Z1818,(R Z5067 u84 84),Z1818,Z1818⟩,⟨Z2700,(R Z5984 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z176,Z3733,(R (R Z7025 u70 70) u118 118),Z176⟩,⟨(R Z1048 u22 22),(R Z4554 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z2036 40),(R Z5263 u84 84),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2965,(R (R Z6176 u82 82) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z424 1),Z3923,(R Z7182 u82 82),(R u1 Z424 1)⟩,⟨Z1341,(R Z4771 u84 84),Z1341,Z1341⟩,⟨(R u108 Z2288 108),(R Z5558 u38 38),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3124,Z6438,Z3124,Z3124⟩⟩,⟨⟨(R u108 Z600 108),(R Z4122 u84 84),(R Z7340 u28 28),(R u108 Z600 108)⟩,⟨Z1553,Z4897,Z1553,Z1553⟩,⟨(R u113 Z2536 113),Z5762,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),(R Z6721 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3561,(R Z6883 u118 118),Z35⟩,⟨(R u79 Z789 79),Z4400,Z7767,(R u79 Z789 79)⟩,⟨(R u108 Z1853 108),Z5140,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6032 u70 70),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3774,(R Z7053 u85 85),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4600 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2108 u42 42),(R (R Z5284 u38 38) u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3003 106),(R (R Z6225 u82 82) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z470,Z4008,(R Z7218 u82 82),Z470⟩,⟨Z1388,Z4811,Z1388,Z1388⟩,⟨Z2338,Z5616,Z2338,Z2338⟩,⟨Z3177,(R (R Z6488 u28 28) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z632 15),Z4168,(R (R Z7411 u28 28) u85 85),(R u15 Z632 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z4928 u38 38) u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2569 113),(R Z5791 u38 38),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,Z6744,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R (R Z6913 u70 70) u82 82),(R u1 Z89 1)⟩,⟨Z888,Z4448,Z888,Z888⟩,⟨Z1901,Z5166,Z1901,Z1901⟩,⟨(R u127 Z2847 127),(R Z6088 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3842,(R Z7095 u28 28),(R u15 Z314 15)⟩,⟨Z1259,Z4704,Z1259,Z1259⟩,⟨(R u106 Z2172 106),(R Z5464 u38 38),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3049 127),Z6272,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z506,Z4052,(R (R Z7255 u82 82) u118 118),Z506⟩,⟨Z1443,Z4839,Z1443,Z1443⟩,⟨Z2382,Z5671,Z2382,Z2382⟩,⟨(R u63 Z3233 63),Z6580,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z682,(R Z4211 u84 84),(R Z7452 u85 85),Z682⟩,⟨(R (R Z1737 u38 38) u42 42),Z5002,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2632 113),Z5836,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3405,(R Z6764 u85 85),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R Z6970 u70 70),(R u65 Z130 65)⟩,⟨(R Z964 u84 84),Z4515,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5227 u84 84),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u49 Z2921 49),(R Z6124 u28 28),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u40 Z357 40),Z3876,Z7139,(R u40 Z357 40)⟩,⟨Z1298,Z4749,Z1298,Z1298⟩,⟨(R (R Z2211 u44 44) u47 47),Z5532,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6316 u85 85),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4088 u38 38),(R (R Z7295 u28 28) u85 85),(R u79 Z555 79)⟩,⟨(R u94 Z1529 94),Z4867,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2517 49),Z5729,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3259 127),Z6690,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4251 u84 84),(R Z7595 u118 118),(R u15 Z733 15)⟩,⟨Z1783,(R Z5026 u38 38),Z1783,Z1783⟩,⟨Z2668,Z5942,Z2668,Z2668⟩,⟨Z3462,(R Z6806 u28 28),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,Z6855,(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z4368,(R (R Z7683 u28 28) u118 118),(R u15 Z760 15)⟩,⟨(R u40 Z1824 40),(R Z5072 u84 84),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2707 49),Z6008,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z185,Z3741,(R Z7035 u70 70),Z185⟩,⟨Z1145,Z4568,Z1145,Z1145⟩,⟨(R u40 Z2040 40),(R (R Z5268 u38 38) u84 84),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2976,(R (R Z6188 u28 28) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z437 65),Z3974,(R Z7187 u82 82),(R u65 Z437 65)⟩,⟨Z1361,(R Z4776 u84 84),Z1361,Z1361⟩,⟨Z2301,Z5578,Z2301,Z2301⟩,⟨(R u63 Z3138 63),Z6448,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z605,Z4136,(R Z7360 u118 118),Z605⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4906,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z5767,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3297 127),(R Z6728 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R (R Z6889 u28 28) u70 70),(R u1 Z39 1)⟩,⟨Z811,Z4414,Z7795,Z811⟩,⟨Z1860,Z5149,Z1860,Z1860⟩,⟨(R u63 Z2811 63),(R Z6040 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,Z7059,(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4616 u38 38),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2116 106),(R Z5304 u84 84),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3008 106),(R Z6232 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z482 u42 42),Z4018,(R (R Z7228 u28 28) u82 82),(R Z482 u42 42)⟩,⟨Z1393,(R Z4817 u38 38),Z1393,Z1393⟩,⟨Z2344,Z5629,Z2344,Z2344⟩,⟨Z3188,Z6537,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z646 79),Z4182,(R (R Z7424 u28 28) u85 85),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4956,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R Z5802 u38 38),Z2594,Z2594⟩,⟨Z3352,(R Z6748 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R Z6919 u70 70),(R u1 Z101 1)⟩,⟨Z923,Z4460,Z923,Z923⟩,⟨Z1912,Z5182,Z1912,Z1912⟩,⟨Z2855,(R (R Z6096 u70 70) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3849,(R Z7105 u118 118),(R u15 Z320 15)⟩,⟨Z1265,Z4728,Z1265,Z1265⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5471,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3061 127),Z6284,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4064,(R (R Z7263 u82 82) u118 118),(R u15 Z518 15)⟩,⟨Z1447,Z4851,Z1447,Z1447⟩,⟨(R u106 Z2393 106),Z5709,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6596 u118 118),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4222 u84 84),(R Z7465 u85 85),(R Z692 u30 30)⟩,⟨(R u106 Z1752 106),Z5009,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2636 113),Z5867,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,Z6775,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z147,Z3670,(R (R Z6976 u28 28) u70 70),Z147⟩,⟨Z969,(R Z4520 u38 38),Z969,Z969⟩,⟨(R u40 Z1983 40),(R Z5236 u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2930 49),Z6140,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u40 Z368 40),Z3881,Z7160,(R u40 Z368 40)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4754,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 Z2223 108),Z5540,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3106,(R Z6340 u85 85),Z3106,Z3106⟩⟩,⟨⟨Z565,Z4100,(R Z7304 u85 85),Z565⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z4873 u38 38),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2524 49),Z5741,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),Z6700,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4320,Z7631,(R u79 Z742 79)⟩,⟨Z1789,Z5033,Z1789,Z1789⟩,⟨Z2679,Z5958,Z2679,Z2679⟩,⟨Z3467,(R Z6820 u28 28),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R (R Z6827 u28 28) u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R Z4334 u38 38),(R Z7649 u28 28),(R u79 Z747 79)⟩,⟨Z1809,Z5054,Z1809,Z1809⟩,⟨Z2690,Z5966,Z2690,Z2690⟩⟩,⟨⟨Z160,Z3701,(R Z6992 u70 70),Z160⟩,⟨(R (R Z991 u24 24) u28 28),Z4531,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z2016,(R Z5248 u84 84),Z2016,Z2016⟩,⟨(R u113 Z2947 113),Z6160,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z3886,(R Z7170 u118 118),Z406⟩,⟨(R u94 Z1321 94),Z4760,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5549,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3112,(R Z6404 u28 28),Z3112,Z3112⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4112,Z7328,(R (R Z588 u28 28) u44 44)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z4880,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2529 113),Z5752,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R Z6710 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,(R Z6872 u118 118),(R u65 Z27 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4378,Z7735,(R u48 (R u15 Z765 15) 48)⟩,⟨Z1834,Z5112,Z1834,Z1834⟩,⟨(R u113 Z2738 113),Z6020,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3760,(R Z7043 u82 82),(R Z192 u84 84)⟩,⟨(R Z1154 u24 24),Z4579,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 (R Z2053 u38 38) 40),(R Z5275 u84 84),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R Z2990 u42 42),(R Z6204 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z3990,(R (R Z7196 u82 82) u85 85),(R u65 Z449 65)⟩,⟨Z1370,Z4799,Z1370,Z1370⟩,⟨Z2313,Z5598,Z2313,Z2313⟩,⟨(R u127 Z3154 127),(R Z6470 u28 28),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4146,Z7387,(R u108 Z610 108)⟩,⟨Z1606,Z4916,Z1606,Z1606⟩,⟨(R u49 Z2545 49),Z5780,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,(R Z6733 u85 85),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R (R Z6901 u70 70) u82 82),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4426,Z7841,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z5156,Z1886,Z1886⟩,⟨(R u63 Z2824 63),(R Z6062 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3816,Z7067,(R Z269 u38 38)⟩,⟨Z1235,Z4648,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5418,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3023 63),(R Z6246 u28 28),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4038,(R (R Z7235 u28 28) u82 82),(R u106 Z492 106)⟩,⟨Z1427,Z4824,Z1427,Z1427⟩,⟨(R u48 Z2352 48),Z5657,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3201 u30 30),Z6558,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4198 u84 84),(R (R Z7431 u28 28) u85 85),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4976,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2608 49),(R Z5809 u38 38),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3372,(R Z6755 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R Z6929 u70 70),(R u65 Z116 65)⟩,⟨Z936,Z4490,Z936,Z936⟩,⟨Z1922,Z5192,Z1922,Z1922⟩,⟨(R u40 Z2871 40),Z6106,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3863,(R Z7115 u28 28),(R u79 Z341 79)⟩,⟨Z1283,Z4739,Z1283,Z1283⟩,⟨(R u106 Z2181 106),(R Z5480 u38 38),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3073,(R Z6300 u85 85),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z531 15),Z4074,(R Z7287 u82 82),(R u15 Z531 15)⟩,⟨(R u94 Z1479 94),Z4858,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z5716,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u127 Z3252 127),Z6628,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4234 u84 84),(R Z7569 u28 28),(R u94 Z709 94)⟩,⟨Z1757,Z5016,Z1757,Z1757⟩,⟨Z2656,(R Z5886 u82 82),Z2656,Z2656⟩,⟨Z3437,(R Z6783 u85 85),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,Z6845,(R u1 Z14 1)⟩,⟨(R u79 Z751 79),Z4348,(R Z7657 u28 28),(R u79 Z751 79)⟩,⟨Z1814,(R Z5063 u84 84),Z1814,Z1814⟩,⟨(R Z2697 u84 84),Z5980,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z165,Z3716,(R Z7000 u70 70),Z165⟩,⟨Z1037,Z4546,Z1037,Z1037⟩,⟨(R Z2028 u104 104),(R Z5258 u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6170 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3918,(R Z7175 u82 82),(R u1 Z415 1)⟩,⟨Z1330,Z4767,Z1330,Z1330⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5554 u38 38),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3116 108),Z6420,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z594,Z4118,(R Z7333 u28 28),Z594⟩,⟨(R u94 Z1545 94),Z4893,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2533 113),(R Z5758 u38 38),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6715 u70 70),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,Z6880,(R u65 Z31 65)⟩,⟨(R u79 Z785 79),Z4390,Z7763,(R u79 Z785 79)⟩,⟨Z1847,Z5128,Z1847,Z1847⟩,⟨Z2764,Z6026,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z199 1),Z3765,(R Z7050 u82 82),(R u1 Z199 1)⟩,⟨Z1174,Z4588,Z1174,Z1174⟩,⟨Z2099,(R (R Z5280 u38 38) u84 84),Z2099,Z2099⟩,⟨Z2995,(R Z6220 u82 82),Z2995,Z2995⟩⟩,⟨⟨Z459,Z3998,(R (R Z7201 u82 82) u85 85),Z459⟩,⟨Z1381,Z4807,Z1381,Z1381⟩,⟨Z2326,Z5611,Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R Z6482 u28 28),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4156 u38 38),(R Z7395 u118 118),(R u15 Z621 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z4923 u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2549 49),Z5787,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,Z6739,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R (R Z6907 u70 70) u82 82),(R u65 Z70 65)⟩,⟨(R Z885 u22 22),(R Z4436 u38 38),(R Z7851 u118 118),(R Z885 u22 22)⟩,⟨(R Z1896 u38 38),(R Z5162 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6078 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3829,(R Z7074 u85 85),(R (R Z273 u22 22) u38 38)⟩,⟨Z1247,Z4686,Z1247,Z1247⟩,⟨(R u106 Z2169 106),Z5454,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3036 63),Z6260,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4046,(R Z7251 u82 82),(R u106 Z503 106)⟩,⟨Z1439,Z4830,Z1439,Z1439⟩,⟨(R u106 Z2379 106),Z5666,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u94 Z3219 94),Z6566,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z671,(R Z4207 u84 84),(R Z7445 u85 85),Z671⟩,⟨(R (R Z1734 u38 38) u42 42),Z4988,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2622 113),(R Z5816 u38 38),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,(R Z6761 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R (R Z6938 u70 70) u85 85),(R u65 Z127 65)⟩,⟨Z943,Z4512,Z943,Z943⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5223 u84 84),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6120,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z349,Z3873,Z7131,Z349⟩,⟨Z1288,Z4743,Z1288,Z1288⟩,⟨Z2203,Z5519,Z2203,Z2203⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6310 u85 85),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4082,(R Z7291 u82 82),(R u79 Z544 79)⟩,⟨(R Z1499 u85 85),Z4863,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2510 49),(R Z5722 u38 38),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z6666 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4244 u84 84),(R Z7577 u28 28),(R u15 Z727 15)⟩,⟨Z1770,(R Z5021 u38 38),Z1770,Z1770⟩,⟨Z2665,Z5922,Z2665,Z2665⟩,⟨Z3456,(R Z6790 u85 85),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,Z6852,(R u65 Z19 65)⟩,⟨(R u79 Z757 79),Z4362,(R Z7675 u28 28),(R u79 Z757 79)⟩,⟨(R u40 Z1819 40),(R Z5068 u84 84),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2701 49),Z5992,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z178,Z3735,(R Z7031 u70 70),Z178⟩,⟨Z1129,(R Z4556 u38 38),Z1129,Z1129⟩,⟨(R u40 Z2037 40),(R Z5265 u84 84),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2966,(R Z6182 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z426 1),Z3931,(R Z7184 u82 82),(R u1 Z426 1)⟩,⟨Z1355,(R Z4773 u84 84),Z1355,Z1355⟩,⟨(R (R u108 Z2293 108) u112 112),Z5563,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R u63 Z3125 63),Z6440,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4123 u84 84),(R (R Z7341 u28 28) u118 118),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4901,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z5763,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R Z6722 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R (R Z6884 u70 70) u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z790 79),Z4404,(R Z7768 u118 118),(R u79 Z790 79)⟩,⟨Z1854,Z5142,Z1854,Z1854⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6034 u70 70) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3793,Z7055,(R u1 Z207 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4602 u38 38),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2110 106),(R Z5289 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3005 106),(R (R Z6226 u82 82) u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z471,Z4010,(R Z7224 u82 82),Z471⟩,⟨Z1389,Z4814,Z1389,Z1389⟩,⟨Z2341,(R Z5617 u38 38),Z2341,Z2341⟩,⟨Z3182,(R Z6490 u28 28),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z633 15),Z4172,(R Z7413 u85 85),(R u15 Z633 15)⟩,⟨(R u88 Z1649 88),(R Z4934 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2570 113),(R Z5793 u38 38),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3342,Z6745,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R (R Z6914 u70 70) u82 82),(R u1 Z91 1)⟩,⟨(R Z889 u22 22),Z4450,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1905,Z5169,Z1905,Z1905⟩,⟨(R u127 Z2849 127),(R Z6090 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3845,Z7097,(R u15 Z315 15)⟩,⟨Z1260,Z4708,Z1260,Z1260⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5465,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3051 127),Z6278,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R Z4054 u84 84),(R Z7256 u82 82),Z512⟩,⟨(R Z1444 u84 84),Z4844,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2383,(R Z5674 u38 38),Z2383,Z2383⟩,⟨(R u63 Z3237 63),Z6588,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z684,(R Z4214 u84 84),(R Z7453 u85 85),Z684⟩,⟨(R u106 Z1749 106),(R Z5003 u38 38),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2633 113),Z5854,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,(R Z6767 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3665,(R (R Z6972 u28 28) u70 70),Z139⟩,⟨(R Z965 u84 84),(R Z4517 u38 38),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5229 u84 84),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2926 49),Z6130,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u40 Z360 40),Z3878,Z7142,(R u40 Z360 40)⟩,⟨Z1308,Z4750,Z1308,Z1308⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5533 u38 38),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3099,(R Z6328 u85 85),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z556 79),Z4090,(R Z7297 u85 85),(R u79 Z556 79)⟩,⟨(R u94 Z1530 94),(R Z4868 u38 38),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2518 49),Z5730,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),Z6692,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4314,Z7596,(R u15 Z735 15)⟩,⟨Z1785,(R Z5027 u38 38),Z1785,Z1785⟩,⟨Z2670,(R Z5954 u70 70),Z2670,Z2670⟩,⟨Z3463,Z6815,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,Z6859,(R u65 Z23 65)⟩,⟨(R u15 Z761 15),Z4370,(R Z7684 u28 28),(R u15 Z761 15)⟩,⟨(R u40 Z1825 40),Z5092,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2712 49),Z6013,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3745,(R (R Z7036 u70 70) u118 118),(R Z188 u84 84)⟩,⟨Z1148,Z4571,Z1148,Z1148⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5269 u84 84),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2978,(R Z6194 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),Z3976,(R (R Z7189 u82 82) u85 85),(R u65 Z440 65)⟩,⟨(R Z1363 u28 28),(R Z4779 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2302,Z5579,Z2302,Z2302⟩,⟨(R u63 Z3140 63),(R Z6454 u28 28),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4138,Z7361,(R u108 Z606 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4910,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,Z5774,Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R (R Z6729 u70 70) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,(R Z6891 u70 70),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4416,(R Z7796 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z1864 108),Z5151,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 Z2814 63),(R Z6050 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3810,Z7062,(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4620 u38 38),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2121,(R Z5306 u84 84),Z2121,Z2121⟩,⟨(R u106 Z3010 106),(R Z6234 u85 85),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z483 u42 42),Z4026,(R (R Z7229 u28 28) u82 82),(R Z483 u42 42)⟩,⟨Z1421,Z4818,Z1421,Z1421⟩,⟨Z2345,Z5640,Z2345,Z2345⟩,⟨Z3191,Z6540,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z647 79),Z4184,(R (R Z7425 u28 28) u85 85),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4963,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),(R Z5804 u38 38),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3353,(R (R Z6749 u82 82) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R (R Z6920 u28 28) u70 70),(R u1 Z103 1)⟩,⟨Z924,Z4462,Z924,Z924⟩,⟨Z1913,Z5184,Z1913,Z1913⟩,⟨Z2859,(R Z6098 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z3854,Z7106,(R u79 Z328 79)⟩,⟨Z1268,Z4730,Z1268,Z1268⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5472,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3062 127),(R Z6286 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4066,(R Z7264 u82 82),(R u15 Z519 15)⟩,⟨Z1464,Z4853,Z1464,Z1464⟩,⟨(R Z2398 u112 112),Z5711,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3248 127),Z6600,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4224 u84 84),(R Z7467 u85 85),(R Z694 u30 30)⟩,⟨(R u106 Z1753 106),Z5011,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2645,Z5868,Z2645,Z2645⟩,⟨Z3420,Z6776,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z149,Z3686,(R (R Z6978 u28 28) u70 70),Z149⟩,⟨Z973,Z4522,Z973,Z973⟩,⟨Z1989,(R Z5237 u84 84),Z1989,Z1989⟩,⟨(R u49 Z2932 49),Z6148,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3882,(R Z7161 u118 118),(R Z374 u24 24)⟩,⟨(R u94 Z1315 94),Z4755,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u108 Z2224 108),(R Z5542 u38 38),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),(R (R Z6342 u85 85) u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z567,Z4102,(R Z7306 u85 85),Z567⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z4874 u38 38),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2525 113),Z5742,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z6702 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),Z4322,(R Z7632 u118 118),(R u79 Z743 79)⟩,⟨Z1796,Z5035,Z1796,Z1796⟩,⟨Z2681,Z5960,Z2681,Z2681⟩,⟨Z3488,(R Z6821 u28 28),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R Z6828 u28 28),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R Z4336 u38 38),(R (R Z7650 u28 28) u118 118),(R u79 Z748 79)⟩,⟨Z1810,Z5055,Z1810,Z1810⟩,⟨Z2694,Z5968,Z2694,Z2694⟩⟩,⟨⟨Z161,Z3703,(R Z6995 u70 70),Z161⟩,⟨(R (R Z992 u24 24) u28 28),Z4534,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R Z2024 u104 104),(R Z5255 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6162 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3902,Z7171,(R u1 Z408 1)⟩,⟨Z1324,Z4762,Z1324,Z1324⟩,⟨(R u108 Z2276 108),Z5550,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u108 Z3113 108),Z6410,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4114,Z7329,(R (R Z589 u28 28) u44 44)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z4881,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2530 113),(R Z5753 u38 38),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R Z6712 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,Z6873,(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z4384,Z7738,(R u15 Z766 15)⟩,⟨(R u40 Z1837 40),Z5113,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2743 113),(R Z6022 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3762,(R Z7044 u82 82),(R Z193 u84 84)⟩,⟨(R u88 Z1161 88),Z4580,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,(R Z5276 u84 84),Z2083,Z2083⟩,⟨(R Z2991 u42 42),(R Z6210 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z3992,(R (R Z7198 u82 82) u85 85),(R u65 Z450 65)⟩,⟨Z1371,Z4803,Z1371,Z1371⟩,⟨Z2314,Z5607,Z2314,Z2314⟩,⟨(R u127 Z3162 127),(R Z6472 u28 28),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4149,Z7392,(R u108 Z611 108)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z4918,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2546 49),Z5781,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,Z6735,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R (R (R Z6902 u70 70) u82 82) u85 85),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4430,(R Z7842 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),(R Z5157 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6064 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3817,(R Z7069 u85 85),(R (R Z270 u22 22) u38 38)⟩,⟨Z1236,Z4676,Z1236,Z1236⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5428,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3024 63),(R Z6248 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4040,(R (R (R Z7236 u28 28) u82 82) u118 118),(R u106 Z498 106)⟩,⟨Z1430,Z4825,Z1430,Z1430⟩,⟨Z2358,Z5660,Z2358,Z2358⟩,⟨(R u94 Z3210 94),Z6560,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4199 u84 84),(R (R (R Z7432 u28 28) u85 85) u118 118),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4977,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),(R Z5810 u38 38),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3373,(R Z6756 u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R (R Z6930 u70 70) u118 118),(R u65 Z117 65)⟩,⟨Z937,Z4496,Z937,Z937⟩,⟨Z1923,(R Z5211 u84 84),Z1923,Z1923⟩,⟨(R Z2881 u24 24),Z6108,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,(R (R Z7116 u28 28) u118 118),(R u79 Z343 79)⟩,⟨Z1285,Z4740,Z1285,Z1285⟩,⟨(R u106 Z2182 106),Z5496,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3082,(R (R Z6301 u28 28) u85 85),Z3082,Z3082⟩⟩,⟨⟨Z536,Z4077,(R (R Z7288 u82 82) u118 118),Z536⟩,⟨(R u94 Z1480 94),(R Z4859 u38 38),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z5717 u38 38),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u127 Z3253 127),Z6660,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4241 u84 84),(R Z7574 u28 28),(R u94 Z713 94)⟩,⟨(R u106 Z1758 106),Z5018,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2657,Z5890,Z2657,Z2657⟩,⟨Z3439,(R Z6784 u85 85),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3508,(R Z6846 u118 118),(R u1 Z15 1)⟩,⟨(R u79 Z753 79),Z4350,(R (R Z7658 u28 28) u118 118),(R u79 Z753 79)⟩,⟨Z1815,(R (R Z5064 u38 38) u84 84),Z1815,Z1815⟩,⟨(R Z2698 u84 84),(R Z5981 u28 28),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z172,Z3719,(R Z7006 u70 70),Z172⟩,⟨Z1038,Z4550,Z1038,Z1038⟩,⟨Z2029,(R (R Z5259 u38 38) u84 84),Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z6172 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3919,(R (R Z7176 u28 28) u82 82),(R u1 Z420 1)⟩,⟨(R u94 Z1333 94),(R Z4769 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5556 u38 38),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u108 Z3117 108),Z6428,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4119,(R Z7334 u28 28),(R u108 Z595 108)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z4895,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2534 113),(R Z5759 u38 38),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z6718 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,(R Z6881 u118 118),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4392,Z7765,(R u79 Z786 79)⟩,⟨Z1848,Z5138,Z1848,Z1848⟩,⟨(R Z2774 u38 38),Z6028,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3769,(R (R Z7051 u82 82) u118 118),(R u1 Z200 1)⟩,⟨(R Z1181 u85 85),(R Z4590 u38 38),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2104 u42 42),(R (R Z5282 u38 38) u84 84),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2997 106),(R Z6222 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z460,Z4000,(R (R Z7215 u28 28) u82 82),Z460⟩,⟨Z1382,Z4808,Z1382,Z1382⟩,⟨Z2329,Z5614,Z2329,Z2329⟩,⟨(R u127 Z3166 127),(R Z6484 u28 28),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4160,Z7396,(R u15 Z622 15)⟩,⟨(R u94 Z1645 94),(R Z4926 u84 84),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2550 49),Z5788,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,Z6740,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3614,(R (R Z6908 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z886 u22 22),Z4438,(R Z7852 u118 118),(R Z886 u22 22)⟩,⟨Z1899,(R Z5163 u38 38),Z1899,Z1899⟩,⟨(R u127 Z2841 127),(R Z6080 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z300,Z3830,(R Z7078 u85 85),Z300⟩,⟨Z1248,Z4690,Z1248,Z1248⟩,⟨(R u106 Z2170 106),(R Z5455 u38 38),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3037 63),Z6264,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4048,(R Z7253 u82 82),(R u106 Z504 106)⟩,⟨(R Z1441 u84 84),Z4833,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u106 Z2380 106),Z5667,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u94 Z3222 94),Z6568,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z676,(R Z4209 u84 84),(R Z7450 u85 85),Z676⟩,⟨(R Z1735 u38 38),Z4991,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2623 113),Z5825,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3380,(R (R Z6762 u82 82) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R (R Z6959 u28 28) u70 70),(R u65 Z128 65)⟩,⟨Z960,Z4513,Z960,Z960⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5225 u84 84),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2912,(R Z6121 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z353,Z3874,Z7134,Z353⟩,⟨Z1296,Z4746,Z1296,Z1296⟩,⟨Z2204,Z5522,Z2204,Z2204⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6312 u85 85),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4084,(R (R Z7292 u82 82) u118 118),(R u79 Z550 79)⟩,⟨(R u94 Z1527 94),Z4865,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2514 49),(R Z5723 u38 38),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R Z6668 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4246 u84 84),Z7591,(R u15 Z731 15)⟩,⟨Z1773,(R Z5023 u38 38),Z1773,Z1773⟩,⟨Z2666,Z5930,Z2666,Z2666⟩,⟨Z3458,(R (R Z6791 u85 85) u118 118),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,Z6853,(R u65 Z20 65)⟩,⟨Z758,Z4364,(R (R Z7676 u28 28) u118 118),Z758⟩,⟨Z1821,(R Z5070 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2705 49),Z5996,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z180,Z3737,(R (R Z7032 u70 70) u118 118),Z180⟩,⟨Z1141,Z4558,Z1141,Z1141⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5266 u84 84),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2969,(R Z6184 u82 82),Z2969,Z2969⟩⟩,⟨⟨Z429,(R Z3938 u38 38),(R Z7185 u82 82),Z429⟩,⟨Z1356,(R Z4774 u84 84),Z1356,Z1356⟩,⟨Z2295,Z5564,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z6442 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z603,Z4130,(R Z7342 u28 28),Z603⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4902,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z5765,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),(R Z6725 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R Z6885 u70 70),(R u1 Z37 1)⟩,⟨(R u79 Z792 79),Z4410,Z7793,(R u79 Z792 79)⟩,⟨(R u108 Z1858 108),Z5145,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6036 u70 70) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3794,(R Z7056 u28 28),(R u1 Z211 1)⟩,⟨(R u88 Z1217 88),(R Z4610 u38 38),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2113 106),(R Z5290 u84 84),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3006,(R (R Z6228 u82 82) u118 118),Z3006,Z3006⟩⟩,⟨⟨Z480,Z4012,(R (R Z7225 u82 82) u118 118),Z480⟩,⟨Z1390,Z4815,Z1390,Z1390⟩,⟨Z2342,(R Z5622 u38 38),Z2342,Z2342⟩,⟨Z3183,(R Z6492 u28 28),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z634 15),Z4178,(R Z7415 u85 85),(R u15 Z634 15)⟩,⟨Z1659,(R Z4935 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2575 113),(R Z5794 u38 38),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3345,(R Z6746 u118 118),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R (R (R Z6915 u70 70) u82 82) u118 118),(R u1 Z92 1)⟩,⟨Z917,Z4452,Z917,Z917⟩,⟨Z1906,Z5171,Z1906,Z1906⟩,⟨(R u127 Z2850 127),(R Z6092 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3847,Z7098,(R u15 Z317 15)⟩,⟨Z1262,Z4722,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5468,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3056 127),Z6280,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4056 u84 84),(R Z7261 u82 82),(R u15 Z513 15)⟩,⟨(R Z1445 u84 84),Z4849,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u106 Z2391 106),(R Z5679 u38 38),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3238 63),Z6590,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z686,(R Z4216 u84 84),(R Z7458 u85 85),Z686⟩,⟨Z1750,Z5004,Z1750,Z1750⟩,⟨(R u113 Z2634 113),Z5860,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3415,Z6769,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3666,(R (R Z6973 u28 28) u70 70),Z141⟩,⟨(R Z966 u84 84),(R Z4518 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z5232 u84 84),Z1977,Z1977⟩,⟨(R u49 Z2927 49),Z6132,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z364,Z3879,(R Z7143 u118 118),Z364⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z4751 u84 84),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5534,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u108 Z3100 108),(R Z6336 u85 85),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4092,(R Z7299 u85 85),(R u79 Z557 79)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z4870 u38 38),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2519 49),Z5738,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3261 127),(R Z6694 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4316,Z7604,(R u15 Z736 15)⟩,⟨Z1786,(R Z5028 u38 38),Z1786,Z1786⟩,⟨Z2671,(R Z5956 u70 70),Z2671,Z2671⟩,⟨Z3464,Z6817,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z6860,(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4371,(R (R Z7685 u28 28) u118 118),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1828,Z5105,Z1828,Z1828⟩,⟨(R u49 Z2713 49),Z6014,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z189,Z3756,(R Z7037 u82 82),Z189⟩,⟨(R Z1150 u24 24),Z4572,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5271 u84 84),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2983,(R Z6196 u82 82),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z441 65),Z3978,(R (R (R Z7190 u28 28) u82 82) u85 85),(R u65 Z441 65)⟩,⟨(R Z1364 u28 28),(R Z4781 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2303,Z5584,Z2303,Z2303⟩,⟨(R u127 Z3151 127),(R Z6456 u28 28),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4140,Z7364,(R u108 Z607 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4911,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),Z5776,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3316 u112 112),(R Z6730 u70 70),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R Z6895 u70 70),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4418,Z7837,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1867 u104 104),Z5152,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6052 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3811,Z7064,(R (R Z244 u70 70) u85 85)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4638,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2122,(R Z5310 u84 84),Z2122,Z2122⟩,⟨Z3013,(R Z6236 u85 85),Z3013,Z3013⟩⟩,⟨⟨(R Z484 u42 42),Z4028,(R (R Z7230 u28 28) u82 82),(R Z484 u42 42)⟩,⟨Z1423,Z4820,Z1423,Z1423⟩,⟨Z2347,Z5642,Z2347,Z2347⟩,⟨Z3194,Z6546,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),Z4186,(R (R Z7426 u28 28) u85 85),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4969,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),(R Z5805 u38 38),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3355,(R Z6751 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R Z6922 u70 70),(R u1 Z104 1)⟩,⟨Z926,Z4466,Z926,Z926⟩,⟨Z1918,Z5185,Z1918,Z1918⟩,⟨Z2860,(R Z6100 u70 70),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z331 79),Z3858,(R Z7108 u28 28),(R u79 Z331 79)⟩,⟨Z1273,Z4732,Z1273,Z1273⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5473 u38 38),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3063 127),(R Z6288 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4068,(R Z7279 u82 82),(R u15 Z524 15)⟩,⟨Z1465,Z4854,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5712,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z6608,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4230 u84 84),(R Z7478 u85 85),(R Z695 u30 30)⟩,⟨Z1754,(R Z5012 u38 38),Z1754,Z1754⟩,⟨Z2647,Z5872,Z2647,Z2647⟩,⟨Z3427,(R Z6777 u118 118),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z150,Z3690,(R (R Z6979 u28 28) u70 70),Z150⟩,⟨Z974,Z4524,Z974,Z974⟩,⟨Z1993,(R Z5245 u84 84),Z1993,Z1993⟩,⟨(R u113 Z2940 113),Z6154,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3883,Z7167,(R u88 Z385 88)⟩,⟨Z1317,Z4757,Z1317,Z1317⟩,⟨Z2241,Z5543,Z2241,Z2241⟩,⟨Z3108,(R (R Z6344 u85 85) u118 118),Z3108,Z3108⟩⟩,⟨⟨Z576,Z4104,(R Z7320 u28 28),Z576⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z4875 u38 38),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2526 113),Z5744,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z6704 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4326,(R Z7643 u28 28),(R u79 Z744 79)⟩,⟨Z1797,Z5044,Z1797,Z1797⟩,⟨Z2684,(R Z5961 u82 82),Z2684,Z2684⟩,⟨Z3489,(R Z6823 u28 28),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z6839,(R u1 Z9 1)⟩,⟨(R u79 Z749 79),Z4338,(R Z7651 u28 28),(R u79 Z749 79)⟩,⟨Z1812,(R Z5060 u84 84),Z1812,Z1812⟩,⟨(R Z2695 u84 84),(R Z5970 u85 85),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z163,Z3704,(R Z6998 u70 70),Z163⟩,⟨(R (R Z995 u24 24) u28 28),Z4542,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z2025 u104 104),(R Z5256 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6164 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3903,(R Z7172 u118 118),(R u1 Z411 1)⟩,⟨(R u94 Z1326 94),Z4763,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u108 Z2277 108),(R Z5551 u38 38),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u108 Z3114 108),Z6412,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4116,(R Z7330 u118 118),(R (R Z590 u28 28) u44 44)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z4882,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2531 113),(R Z5755 u38 38),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6713 u70 70),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,Z6878,(R u65 Z29 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4386 u38 38),(R Z7739 u118 118),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1842 u44 44),Z5117,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6024 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩⟩,⟨⟨Z194,Z3763,(R Z7047 u82 82),Z194⟩,⟨(R u88 Z1162 88),Z4584,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2095,(R (R Z5277 u38 38) u84 84),Z2095,Z2095⟩,⟨Z2992,(R Z6212 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),Z3994,(R (R Z7199 u82 82) u85 85),(R u65 Z452 65)⟩,⟨Z1375,(R Z4804 u38 38),Z1375,Z1375⟩,⟨(R Z2318 u47 47),(R Z5608 u38 38),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3163 127),(R Z6478 u28 28),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z612,Z4151,(R Z7393 u118 118),Z612⟩,⟨(R (R Z1629 u28 28) u30 30),Z4919,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2547 49),Z5782,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3322,(R Z6736 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R (R Z6904 u70 70) u82 82),(R u65 Z63 65)⟩,⟨Z878,Z4432,(R Z7849 u118 118),Z878⟩,⟨(R Z1893 u38 38),(R Z5159 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6066 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3823,(R (R Z7070 u28 28) u85 85),(R (R Z271 u22 22) u38 38)⟩,⟨Z1241,Z4682,Z1241,Z1241⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5429,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3025 63),Z6254,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z499,Z4042,(R (R Z7237 u28 28) u82 82),Z499⟩,⟨Z1433,Z4828,Z1433,Z1433⟩,⟨(R u48 Z2364 48),Z5662,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u94 Z3213 94),(R Z6562 u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4202 u84 84),(R (R Z7433 u28 28) u85 85),(R u79 Z660 79)⟩,⟨Z1712,Z4978,Z1712,Z1712⟩,⟨(R u49 Z2610 49),(R Z5814 u38 38),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R Z6758 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R Z6931 u70 70),(R u65 Z118 65)⟩,⟨Z940,Z4506,Z940,Z940⟩,⟨Z1955,(R Z5220 u84 84),Z1955,Z1955⟩,⟨(R u88 Z2892 88),(R Z6110 u85 85),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R Z7117 u28 28),(R u79 Z344 79)⟩,⟨Z1286,Z4741,Z1286,Z1286⟩,⟨(R u106 Z2187 106),Z5506,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3092 u44 44),(R (R Z6302 u28 28) u85 85),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4078,(R Z7289 u82 82),(R u79 Z539 79)⟩,⟨(R u94 Z1483 94),Z4860,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z5719 u38 38),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3254 127),Z6662,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4242 u84 84),(R Z7575 u28 28),(R u94 Z716 94)⟩,⟨Z1761,Z5019,Z1761,Z1761⟩,⟨Z2662,(R Z5906 u28 28),Z2662,Z2662⟩,⟨Z3451,(R Z6785 u85 85),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3510,Z6847,(R u1 Z16 1)⟩,⟨(R u79 Z754 79),Z4358,(R Z7659 u28 28),(R u79 Z754 79)⟩,⟨Z1817,(R Z5065 u84 84),Z1817,Z1817⟩,⟨(R Z2699 u84 84),(R Z5982 u28 28),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z174,Z3722,(R Z7024 u70 70),Z174⟩,⟨(R Z1046 u22 22),Z4551,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5260 u84 84),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2961,(R (R Z6174 u82 82) u85 85),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z421 1),Z3922,(R Z7178 u82 82),(R u1 Z421 1)⟩,⟨(R Z1338 u82 82),(R Z4770 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5557 u38 38),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3119,Z6436,Z3119,Z3119⟩⟩,⟨⟨Z599,Z4120,(R Z7339 u28 28),Z599⟩,⟨(R u94 Z1549 94),Z4896,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2535 113),(R Z5760 u38 38),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z6719 u28 28) u70 70),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3560,Z6882,(R u65 Z34 65)⟩,⟨(R u79 Z787 79),Z4398,(R Z7766 u118 118),(R u79 Z787 79)⟩,⟨(R u108 Z1852 108),(R Z5139 u38 38),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6030 u70 70),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,(R Z7052 u82 82),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4592 u38 38),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2107 u42 42),(R (R Z5283 u38 38) u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3002,(R Z6224 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z462,Z4006,(R Z7217 u82 82),Z462⟩,⟨Z1387,Z4810,Z1387,Z1387⟩,⟨Z2330,Z5615,Z2330,Z2330⟩,⟨Z3175,(R (R Z6486 u28 28) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z630 15),Z4166,(R Z7397 u118 118),(R u15 Z630 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z4927 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2551 49),(R Z5790 u38 38),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,Z6742,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R (R Z6911 u70 70) u82 82),Z88⟩,⟨(R Z887 u22 22),Z4446,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1900,(R Z5164 u38 38),Z1900,Z1900⟩,⟨(R u127 Z2846 127),(R Z6086 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3832,(R Z7081 u85 85),(R u15 Z308 15)⟩,⟨Z1254,Z4692,Z1254,Z1254⟩,⟨(R u106 Z2171 106),Z5463,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3045 127),Z6270,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4050,(R Z7254 u82 82),(R u106 Z505 106)⟩,⟨(R Z1442 u84 84),Z4835,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u106 Z2381 106),Z5669,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3224 u118 118),Z6572,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z678,(R Z4210 u84 84),(R (R Z7451 u85 85) u118 118),Z678⟩,⟨(R Z1736 u42 42),Z4992,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2624 113),Z5835,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,(R Z6763 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R Z6961 u70 70),(R u65 Z129 65)⟩,⟨Z961,Z4514,Z961,Z961⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z5226 u38 38) u84 84),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2920 49),(R Z6122 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z354,Z3875,Z7136,Z354⟩,⟨Z1297,Z4748,Z1297,Z1297⟩,⟨(R (R Z2210 u44 44) u47 47),Z5530,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6314 u85 85),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4086 u38 38),(R Z7294 u85 85),(R u79 Z551 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z4866,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2515 49),(R Z5724 u38 38),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),Z6672,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4250 u84 84),Z7594,(R u15 Z732 15)⟩,⟨Z1782,(R Z5024 u38 38),Z1782,Z1782⟩,⟨Z2667,Z5938,Z2667,Z2667⟩,⟨Z3460,(R Z6792 u85 85),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R Z6854 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),Z4366,(R Z7682 u28 28),(R u15 Z759 15)⟩,⟨Z1822,(R Z5071 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2706 49),Z6000,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z182,Z3739,(R (R Z7034 u70 70) u118 118),Z182⟩,⟨Z1142,Z4560,Z1142,Z1142⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5267 u84 84),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2972,(R (R Z6186 u28 28) u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z434 65),Z3967,(R (R Z7186 u82 82) u118 118),(R u65 Z434 65)⟩,⟨Z1357,(R (R Z4775 u38 38) u84 84),Z1357,Z1357⟩,⟨Z2300,Z5574,Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6444 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4132,Z7358,(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4903,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),Z5766,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3295 127),(R Z6727 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R Z6888 u70 70),(R u1 Z38 1)⟩,⟨(R Z810 u112 112),Z4412,(R Z7794 u118 118),(R Z810 u112 112)⟩,⟨(R u108 Z1859 108),(R Z5148 u38 38),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2806,(R Z6038 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),Z3799,Z7058,(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R Z4614 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2115 106),(R Z5300 u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3007 106),(R Z6230 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4016 u38 38),(R Z7226 u82 82),(R Z481 u42 42)⟩,⟨Z1392,Z4816,Z1392,Z1392⟩,⟨Z2343,(R Z5624 u38 38),Z2343,Z2343⟩,⟨Z3185,Z6536,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z645 79),Z4180,(R Z7422 u85 85),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4936 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z5795 u38 38),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3351,Z6747,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R (R Z6916 u70 70) u82 82),(R u1 Z100 1)⟩,⟨Z922,Z4458,Z922,Z922⟩,⟨Z1911,Z5178,Z1911,Z1911⟩,⟨(R u127 Z2852 127),(R (R Z6094 u70 70) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3848,Z7104,(R u15 Z318 15)⟩,⟨Z1264,Z4726,Z1264,Z1264⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5470,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3057 127),Z6282,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4062,(R Z7262 u82 82),(R u15 Z517 15)⟩,⟨(R Z1446 u84 84),(R Z4850 u38 38),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u106 Z2392 106),(R Z5708 u38 38),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3241 63),Z6592,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,(R (R Z4218 u38 38) u84 84),(R Z7462 u85 85),Z689⟩,⟨Z1751,Z5007,Z1751,Z1751⟩,⟨(R u113 Z2635 113),Z5861,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,Z6770,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z146,Z3668,(R (R Z6974 u28 28) u70 70),Z146⟩,⟨(R Z967 u84 84),(R Z4519 u38 38),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1978 40),(R Z5233 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2929 49),Z6136,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u40 Z366 40),Z3880,Z7144,(R u40 Z366 40)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4753,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 Z2217 108),Z5539,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3105 108),(R Z6338 u85 85),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z562,Z4098,(R Z7303 u85 85),Z562⟩,⟨(R u94 Z1532 94),(R Z4871 u38 38),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2520 49),Z5740,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3262 127),(R Z6696 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4318,Z7629,(R (R u15 Z741 15) u47 47)⟩,⟨Z1788,Z5030,Z1788,Z1788⟩,⟨Z2678,Z5957,Z2678,Z2678⟩,⟨Z3465,(R Z6819 u28 28),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,Z6862,(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4372,(R Z7686 u28 28),(R u15 Z763 15)⟩,⟨(R u40 Z1830 40),(R Z5106 u38 38),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2717 49),Z6016,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3758,(R (R Z7038 u82 82) u85 85),(R Z190 u84 84)⟩,⟨(R Z1151 u24 24),Z4577,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2049 40),(R Z5272 u84 84),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z2986 u42 42),(R Z6198 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3982 u84 84),(R (R Z7192 u82 82) u85 85),(R u65 Z446 65)⟩,⟨(R Z1366 u28 28),(R Z4782 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2304,Z5586,Z2304,Z2304⟩,⟨(R u127 Z3152 127),(R Z6460 u28 28),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z608,Z4142,Z7369,Z608⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4912 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z5777,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R Z6731 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R (R Z6899 u70 70) u118 118),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4420,(R Z7838 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5154,Z1871,Z1871⟩,⟨(R u63 Z2820 63),(R (R Z6054 u28 28) u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z249,Z3813,Z7065,Z249⟩,⟨(R u88 Z1228 88),Z4640,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2135,(R Z5311 u84 84),Z2135,Z2135⟩,⟨Z3018,Z6242,Z3018,Z3018⟩⟩,⟨⟨(R Z485 u42 42),Z4030,(R (R Z7232 u28 28) u82 82),(R Z485 u42 42)⟩,⟨Z1424,Z4821,Z1424,Z1424⟩,⟨Z2348,Z5653,Z2348,Z2348⟩,⟨(R Z3199 u30 30),Z6548,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z656 79),Z4188,(R (R Z7428 u28 28) u85 85),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4970 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z5806 u38 38),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R (R Z6752 u28 28) u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z113,Z3635,(R Z6926 u70 70),Z113⟩,⟨Z927,Z4468,Z927,Z927⟩,⟨Z1919,Z5190,Z1919,Z1919⟩,⟨(R u40 Z2865 40),(R Z6102 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,(R Z7109 u28 28),(R u79 Z335 79)⟩,⟨Z1274,Z4733,Z1274,Z1274⟩,⟨(R u106 Z2179 106),(R Z5476 u38 38),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3068,Z6290,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z525 15),Z4070,(R Z7280 u82 82),(R u15 Z525 15)⟩,⟨(R Z1470 u30 30),Z4856,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5714,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),Z6616,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4231 u84 84),(R (R Z7484 u85 85) u118 118),(R u94 Z703 94)⟩,⟨(R u106 Z1755 106),Z5013,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2652,Z5874,Z2652,Z2652⟩,⟨Z3432,Z6778,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z158,Z3691,(R (R (R Z6980 u28 28) u70 70) u118 118),Z158⟩,⟨Z980,Z4529,Z980,Z980⟩,⟨(R Z2003 u47 47),(R Z5246 u84 84),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u113 Z2943 113),Z6156,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3884,(R Z7168 u118 118),(R u88 Z396 88)⟩,⟨Z1318,Z4758,Z1318,Z1318⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5546,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6346 u85 85),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z586 u28 28),Z4110,Z7322,(R Z586 u28 28)⟩,⟨(R u94 Z1538 94),Z4877,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2527 113),Z5750,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),Z6706,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4330,(R Z7646 u28 28),(R u79 Z745 79)⟩,⟨Z1798,Z5048,Z1798,Z1798⟩,⟨Z2685,(R Z5962 u82 82),Z2685,Z2685⟩,⟨Z3491,(R Z6825 u28 28),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38761 ok38761)
