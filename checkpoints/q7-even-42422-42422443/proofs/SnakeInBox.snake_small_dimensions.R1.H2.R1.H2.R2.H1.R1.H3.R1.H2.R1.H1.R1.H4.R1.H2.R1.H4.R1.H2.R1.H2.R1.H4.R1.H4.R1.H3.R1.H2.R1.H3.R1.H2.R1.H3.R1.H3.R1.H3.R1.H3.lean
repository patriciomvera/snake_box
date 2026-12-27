import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s33712 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878287698908119056) (lf 134154915053604) (lf 90117)) (node (lf 1335331) (lf 864774697781821464) (lf 1335331) (lf 1335331)) (node (lf 131405532717255) (lf 1135019264605585484) (lf 131405532717255) (lf 131405532717255)) (node (lf 136355885498596) (lf 828737101985251336) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 684626317392527492) (lf 119857706909736) (lf 1098989367538040874) (lf 684626317392527492)) (node (lf 1466419) (lf 918820092333621276) (lf 1466419) (lf 1466419)) (node (lf 6107521051) (lf 105014500835340) (lf 6107521051) (lf 6107521051)) (node (lf 17249050869) (lf 9003056017858387312648) (lf 17249050869) (lf 17249050869))) (node (node (lf 14161436819) (lf 112155823800355) (lf 1098997069488488516) (lf 14161436819)) (node (lf 66524816023577) (lf 136347495596072) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876069) (lf 105014500868134) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 14496399372) (lf 3522833) (lf 3522833))) (node (node (lf 119309428007049) (lf 1134986279256391696) (lf 119309428007049) (lf 119309428007049)) (node (lf 112163408068740) (lf 136347495596084) (lf 112163408068740) (lf 112163408068740)) (node (lf 1957999) (lf 107764958199876) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 8560235087493820203028) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1335431) (lf 1080971122617221136) (lf 7231952430489609371686) (lf 1335431)) (node (lf 56628003282983) (lf 85765396955164) (lf 56628003282983) (lf 56628003282983)) (node (lf 102158438002440724053245970) (lf 1135024762163740756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 747672312182259720) (lf 2039929) (lf 2039929))) (node (node (lf 9887580933094851559428) (lf 100060054863924) (lf 972886383109128242) (lf 9887580933094851559428)) (node (lf 64324987412517) (lf 95661001654312) (lf 64324987412517) (lf 64324987412517)) (node (lf 6107602973) (lf 127556167467020) (lf 6107602973) (lf 6107602973)) (node (lf 2056415) (lf 97859890610188) (lf 2056415) (lf 2056415))) (node (node (lf 83418980840616371656237060) (lf 131954482479188) (lf 118760812675146) (lf 83418980840616371656237060)) (node (lf 12550824091) (lf 1080959575597154350) (lf 12550824091) (lf 12550824091)) (node (lf 7449944167) (lf 1098983323579875366) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 1098959680723779604) (lf 3309861) (lf 3309861))) (node (node (lf 12550627475) (lf 918813494458548240) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575395639430) (lf 918834385984782390) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855513644349823500462) (lf 111063493083210) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375457) (lf 1044926379994693668) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 89620667072540) (lf 972888581327110182) (lf 2483200005)) (node (lf 57728185999399) (lf 783712103512260636) (lf 57728185999399) (lf 57728185999399)) (node (lf 7852433477) (lf 1135039055815114848) (lf 7852433477) (lf 7852433477)) (node (lf 141303956283609) (lf 9002812823478508863496) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892722831) (lf 837769597188259894) (lf 882806689282687032) (lf 13892722831)) (node (lf 101717107957911) (lf 131948911951912) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 1004411578487455764) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 108856349114380) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282175639) (lf 138551552344160) (lf 12282175639) (lf 12282175639)) (node (lf 532543) (lf 1135002771931267118) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 860288695843356722) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 1098959680723828756) (lf 3277107) (lf 3277107))) (node (node (lf 1319067) (lf 7526974227183351070744) (lf 1319067) (lf 1319067)) (node (lf 129206509478091) (lf 918839882737614912) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986896947) (lf 1099005867393450088) (lf 7986896947) (lf 7986896947)) (node (lf 3260781) (lf 97863783039012) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13355835527) (lf 1116999920441557020) (lf 945857082320945194) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 7084387479601361141788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571270) (lf 1004403881100640264) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615707) (lf 972886380290555912) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715081) (lf 1135014320964337722) (lf 118759604715576) (lf 10805715081)) (node (lf 31339772813337) (lf 1116998268757737512) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892581) (lf 122607492284452) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 118760409694220) (lf 3293443) (lf 3293443))) (node (node (lf 10330428900450345582600) (lf 7526974222785304559632) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 2105537) (lf 963875879145439284) (lf 2105537) (lf 2105537)) (node (lf 136355549880548) (lf 1004418177973239864) (lf 136355549880548) (lf 136355549880548)) (node (lf 3522881) (lf 9002839851673342902292) (lf 3522881) (lf 3522881))) (node (node (lf 2214830097) (lf 783709904489005080) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710733) (lf 963875879816708160) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867093) (lf 666607514057605128) (lf 68727597867093) (lf 68727597867093)) (node (lf 3424633) (lf 1098986069003108388) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 90119) (lf 89619861766160) (lf 801731996492840998) (lf 90119)) (node (lf 417827) (lf 918817892505059352) (lf 417827) (lf 417827)) (node (lf 16174932113) (lf 1080976068271931468) (lf 16174932113) (lf 16174932113)) (node (lf 8121147479) (lf 945830694041714696) (lf 8121147479) (lf 8121147479))) (node (node (lf 83572548509828) (lf 131954482479144) (lf 1099005860212703274) (lf 83572548509828)) (node (lf 63225878437907) (lf 963856087936303132) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407790235) (lf 122607492284428) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056879) (lf 801722100888010764) (lf 1056879) (lf 1056879))) (node (node (lf 46730922074131) (lf 1117004868713644108) (lf 972888583474593862) (lf 46730922074131)) (node (lf 136902151184567) (lf 1117012562409111592) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047258149) (lf 860288695038050342) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 134148204101644) (lf 3326229) (lf 3326229))) (node (node (lf 7969822186296669536392) (lf 79170474770448) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630279) (lf 1135026961187029044) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 945864786217418822) (lf 7584210991) (lf 7584210991)) (node (lf 3539279) (lf 118757188796436) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1597579) (lf 878297595049787416) (lf 828753598149492774) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 927827290380107804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361344659) (lf 1135026961187029076) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950943288) (lf 891787497708011528) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9887797112474035109892) (lf 105564055535668) (lf 9002956961756329164850) (lf 9887797112474035109892)) (node (lf 64325255864341) (lf 927837185984806952) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510256205) (lf 134155384815628) (lf 6510256205) (lf 6510256205)) (node (lf 2023615) (lf 111055640756236) (lf 2023615) (lf 2023615))) (node (node (lf 702645114753925252) (lf 1080981571400237142) (lf 1098997070428012626) (lf 702645114753925252)) (node (lf 1126004372998078618) (lf 8043645202929371578414) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7986798631) (lf 122607894986794) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 7231871355800711905300) (lf 3309863) (lf 3309863))) (node (node (lf 8043618171440365453450) (lf 1080943082922999824) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7047012361) (lf 1080963973643927606) (lf 7047012361) (lf 7047012361)) (node (lf 1657395039200723052) (lf 1044957723190165586) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3514795) (lf 101158828195876) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 864780749122306076) (lf 9002956955159259398182) (lf 13221568645)) (node (lf 57727112224777) (lf 864776894657495068) (lf 57727112224777) (lf 57727112224777)) (node (lf 1761367) (lf 122608834625599) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 7748461248061741924360) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13892706439) (lf 981884785264377910) (lf 8560181064089500958776) (lf 13892706439)) (node (lf 100617327796375) (lf 100061195714600) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 118760074805268) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 118759201587212) (lf 17249018097) (lf 17249018097))) (node (node (lf 12282159239) (lf 684626310882066448) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 837769590141796404) (lf 1581247) (lf 1581247)) (node (lf 8121098345) (lf 909832140035276850) (lf 8121098345) (lf 8121098345)) (node (lf 3359031) (lf 7748434233061047418900) (lf 3359031) (lf 3359031))) (node (node (lf 1826977) (lf 783709901133512728) (lf 1826977) (lf 1826977)) (node (lf 120410416439435) (lf 9298077853035035983936) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846332147) (lf 747672307484426248) (lf 16846332147) (lf 16846332147)) (node (lf 3375473) (lf 909828284765110308) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7305658333200028598407) (lf 4496719912) (lf 891820483057057834) (lf 7305658333200028598407)) (node (lf 16040452239) (lf 7600923335263932383260) (lf 16040452239) (lf 16040452239)) (node (lf 9076798001593970114710) (lf 1004411577682149384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 7748542312855034740744) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 105564055699520) (lf 1098979471933669432) (lf 1204243)) (node (lf 66524816023607) (lf 981896874993221672) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 108864469516324) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 118760543928332) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462601) (lf 8855139796094808195088) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 1116998268757737524) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 1044957721445335096) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 972885281584218132) (lf 3260741) (lf 3260741))) (node (node (lf 4362346521) (lf 918817891967991832) (lf 4362346521) (lf 4362346521)) (node (lf 7315496973) (lf 9150566950839874437184) (lf 7315496973) (lf 7315496973)) (node (lf 68727329169461) (lf 6789068426640514777096) (lf 68727329169461) (lf 68727329169461)) (node (lf 3187075) (lf 108858899480612) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780748316999696) (lf 1098969576328478758) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 981868287690965016) (lf 55528894308389) (lf 55528894308389)) (node (lf 131955221430416) (lf 981897974504915022) (lf 131955221430416) (lf 131955221430416)) (node (lf 16712130791) (lf 1098953083654012936) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033271307) (lf 927848737299611694) (lf 972878686527619122) (lf 5033271307)) (node (lf 1089973376620322978) (lf 1116978477548601372) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1126021967331803290) (lf 122608700391436) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 115457138689183988937637950) (lf 909808493555515404) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 46732801155093) (lf 1080977173353726030) (lf 1098997069622706246) (lf 46732801155093)) (node (lf 136352328261814) (lf 1117024657037197352) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852564549) (lf 1004411579695415334) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 828743699055018004) (lf 3490073) (lf 3490073))) (node (node (lf 1946378251) (lf 837748701971038224) (lf 1946378251) (lf 1946378251)) (node (lf 5839052807) (lf 1135043453861691444) (lf 5839052807) (lf 5839052807)) (node (lf 16175194343) (lf 108864469827654) (lf 16175194343) (lf 16175194343)) (node (lf 3293523) (lf 1098959680724369428) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1089541) (lf 927848735823216664) (lf 7748515307749944885286) (lf 1089541)) (node (lf 1035927981531652258) (lf 1080949679992406044) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970752647314) (lf 1117024657037197396) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710125199416) (lf 1098953083654062088) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1140973575) (lf 5637570595) (lf 1044932977333436466) (lf 1140973575)) (node (lf 31339772796967) (lf 100059182432296) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510190621) (lf 1004393986301149204) (lf 6510190621) (lf 6510190621)) (node (lf 8658067577) (lf 7248052236) (lf 8658067577) (lf 8658067577))) (node (node (lf 85772108734596) (lf 1080983770423492698) (lf 127557845221480) (lf 85772108734596)) (node (lf 2072763) (lf 918829987938271278) (lf 2072763) (lf 2072763)) (node (lf 15638257863) (lf 111063492804650) (lf 15638257863) (lf 15638257863)) (node (lf 3506473) (lf 8560036929110215540756) (lf 3506473) (lf 3506473))) (node (node (lf 10805813397) (lf 1080943082923098128) (lf 10805813397) (lf 10805813397)) (node (lf 1663051) (lf 1080963973644025910) (lf 1663051) (lf 1663051)) (node (lf 1974511) (lf 127558315868264) (lf 1974511) (lf 1974511)) (node (lf 3260771) (lf 134148203560996) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2617319431) (lf 89620667334684) (lf 9003056034351061729318) (lf 2617319431)) (node (lf 10920940888539839889416) (lf 85768349843484) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 119311441748167) (lf 105012487553032) (lf 119311441748167) (lf 119311441748167)) (node (lf 136904835801273) (lf 9002839845076273135624) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143082815497) (lf 1080971125167358006) (lf 8560199078488010473528) (lf 18143082815497)) (node (lf 7010591510958326464662) (lf 864793387331960872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 105013293449236) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 909828284765110284) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 684626313834856464) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 100062001020980) (lf 1581121) (lf 1581121)) (node (lf 108807751488355205487820840) (lf 1044957721042681906) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359035) (lf 9002812830075578630164) (lf 3359035) (lf 3359035))) (node (node (lf 1826971) (lf 918817891967893528) (lf 1826971) (lf 1826971)) (node (lf 8634058123378647646346) (lf 9150512907644345892928) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880243) (lf 882780298318807048) (lf 16577880243) (lf 16577880243)) (node (lf 3506545) (lf 101162317971492) (lf 3506545) (lf 3506545)))) (node (node (node (lf 22541666230281) (lf 102265520603176) (lf 1098986069003108394) (lf 22541666230281)) (node (lf 1974447) (lf 864776896805077020) (lf 1974447) (lf 1974447)) (node (lf 136354006220952) (lf 1044957718224109576) (lf 136354006220952) (lf 136354006220952)) (node (lf 16846315707) (lf 9002920909869565952008) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 105559559241763) (lf 972888583340376132) (lf 10134659219)) (node (lf 35737953542185) (lf 1135019264605519912) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892515) (lf 122609640030244) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 118760812396556) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349909) (lf 79168327188496) (lf 101715631349909) (lf 101715631349909)) (node (lf 1663171) (lf 112156629106740) (lf 1663171) (lf 1663171)) (node (lf 68727060930667) (lf 891820491177246788) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424585) (lf 972886381095862292) (lf 3424585) (lf 3424585))) (node (node (lf 6510092321) (lf 1116976278525083672) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339945998) (lf 1135012667535917120) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 112434528969722038816768052) (lf 7748299118475156291592) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3383707) (lf 1044946171204288548) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 107212048072720) (lf 972875387187380262) (lf 1335429)) (node (lf 10773348927598900822020) (lf 981868288093667352) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 50033618231379) (lf 1135020364117311566) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 7305658325498614562824) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 107214061436974) (lf 972885283597484082) (lf 13624369291)) (node (lf 31339638579237) (lf 981870487116922908) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389402715) (lf 115461539381260) (lf 8389402715) (lf 8389402715)) (node (lf 2105567) (lf 81371108376588) (lf 2105567) (lf 2105567))) (node (node (lf 83418980732527781374738436) (lf 119859854393428) (lf 8560235117180634153034) (lf 83418980732527781374738436)) (node (lf 136352328261784) (lf 864786790262145070) (lf 136352328261784) (lf 136352328261784)) (node (lf 15638241477) (lf 122610043371558) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 945837291111481364) (lf 3178789) (lf 3178789))) (node (node (lf 10537361555) (lf 864770299735310352) (lf 10537361555) (lf 10537361555)) (node (lf 118211393151111) (lf 864791190456238134) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943791) (lf 945866985240674378) (lf 16040943791) (lf 16040943791)) (node (lf 3473751) (lf 882796790993436708) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630585349) (lf 107212585041944) (lf 972886382303821862) (lf 4630585349)) (node (lf 31338833174565) (lf 7084333436405832597532) (lf 31338833174565) (lf 31338833174565)) (node (lf 5704933397) (lf 1080981565830070358) (lf 5704933397) (lf 5704933397)) (node (lf 136905775456473) (lf 7748434226463977652232) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5301985295) (lf 119857706909748) (lf 7453367412465659838520) (lf 5301985295)) (node (lf 93694038668630720082395158) (lf 5637570600) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389304349) (lf 1004403881905946644) (lf 8389304349) (lf 8389304349)) (node (lf 8658034801) (lf 882796790993436684) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838675991) (lf 131954482479200) (lf 5838675991) (lf 5838675991)) (node (lf 16980123805) (lf 1080959575597416494) (lf 16980123805) (lf 16980123805)) (node (lf 16577781959) (lf 127556167467050) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 828743699055067156) (lf 3359023) (lf 3359023))) (node (node (lf 221207) (lf 9298275985030361579536) (lf 221207) (lf 221207)) (node (lf 99740291179273090748661770) (lf 981886979388637242) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105585) (lf 134155385634932) (lf 2105585) (lf 2105585)) (node (lf 3228009) (lf 909824986230177828) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10134560903) (lf 89620667432988) (lf 118759201587242) (lf 10134560903)) (node (lf 10994736881380318601250) (lf 7084369465202851627036) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311441649815) (lf 105012487602184) (lf 119311441649815) (lf 119311441649815)) (node (lf 9187586568371679461560) (lf 8560172030501967134728) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1224996691971768328) (lf 102265520816186) (lf 8560235107285029503032) (lf 1224996691971768328)) (node (lf 9076653868811560468630) (lf 105558753935400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 122606686879780) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 101162317971468) (lf 3227907) (lf 3227907))) (node (node (lf 10330320810210796666888) (lf 702640709391581200) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1441222253865320480) (lf 102261024309300) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1117024664621465828) (lf 1004410481391730744) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375425) (lf 7748461254658811691028) (lf 3375425) (lf 3375425))) (node (node (lf 1564815) (lf 1080947480969150488) (lf 1564815) (lf 1564815)) (node (lf 59928551710789) (lf 1080969471202066496) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224480056519836713138) (lf 118756382703624) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309941) (lf 945863679390810148) (lf 3309941) (lf 3309941)))) (node (node (node (lf 79790579942186610048679940) (lf 10939433000) (lf 945866977925742634) (lf 79790579942186610048679940)) (node (lf 1974465) (lf 7600977378459460927516) (lf 1974465) (lf 1974465)) (node (lf 1794139) (lf 105013292728332) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1044953869933412360) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 1080969474624847936) (lf 8560235113882099269700) (lf 12013723795)) (node (lf 66524279119913) (lf 117653516222504) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990851) (lf 127558314950692) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 1044950569250865164) (lf 3375377) (lf 3375377))) (node (node (lf 119309428007061) (lf 79170474672144) (lf 119309428007061) (lf 119309428007061)) (node (lf 6778691653) (lf 1080977167783411764) (lf 6778691653) (lf 6778691653)) (node (lf 13429734148749317144652) (lf 1004418178778546244) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3244363) (lf 7748542319452104507412) (lf 3244363) (lf 3244363))) (node (node (lf 10805780625) (lf 9150404799263056248856) (lf 10805780625) (lf 10805780625)) (node (lf 13893197967) (lf 963882476215369804) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028069) (lf 9002677715489687502856) (lf 139104933028069) (lf 139104933028069)) (node (lf 10939293736) (lf 115455969345572) (lf 10939293736) (lf 10939293736)))))) (node (node (node (node (node (lf 155653) (lf 89619861667856) (lf 127550597431332) (lf 155653)) (node (lf 303139) (lf 8855301930079440338968) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 963882476886474828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554908754148) (lf 882780298319003656) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 79174032212100) (lf 119859854393384) (lf 127557845188650) (lf 79174032212100)) (node (lf 32439284441139) (lf 8855355975473992138780) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407855819) (lf 122606686879756) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468946164) (lf 1098953083654602760) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 7748434236364146507923) (lf 112163272949836) (lf 1044942872938086468) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 138546787287080) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315726437) (lf 122606686912550) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 134154915053580) (lf 3178773) (lf 3178773))) (node (node (lf 6789122479188201341064) (lf 783705506442493968) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1026932878448541828) (lf 138546787287092) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211051) (lf 1098986074036666436) (lf 7584211051) (lf 7584211051)) (node (lf 3440975) (lf 945837292856688660) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597575) (lf 1134996725959720976) (lf 7305739406784581795878) (lf 1597575)) (node (lf 56628540153895) (lf 819740897712603164) (lf 56628540153895) (lf 56628540153895)) (node (lf 102158438020455122562727954) (lf 119853210615892) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926621122665) (lf 9002758780282980319240) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 81000833945388945089052676) (lf 102265520603188) (lf 8560181060790966075442) (lf 81000833945388945089052676)) (node (lf 64324987412501) (lf 819750793317302312) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389353549) (lf 127558314950668) (lf 8389353549) (lf 8389353549)) (node (lf 2056383) (lf 101158828146700) (lf 2056383) (lf 2056383))) (node (node (lf 86321931657363) (lf 136352529055828) (lf 1044946171472969802) (lf 86321931657363)) (node (lf 16845856947) (lf 9297978763947629002798) (lf 16845856947) (lf 16845856947)) (node (lf 7986815079) (lf 1099000915765919782) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 747678904822841364) (lf 3326245) (lf 3326245))) (node (node (lf 14698111123) (lf 918813495263854608) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 9150503894947532996662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 1098989372571549770) (lf 1974385) (lf 1974385)) (node (lf 3440993) (lf 91266713174052) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 819744752848519196) (lf 8560199068592405823526) (lf 4630683653)) (node (lf 57727112241161) (lf 9150368772665060474908) (lf 57727112241161) (lf 57727112241161)) (node (lf 5704818709) (lf 1135043453861691488) (lf 5704818709) (lf 5704818709)) (node (lf 141303956283577) (lf 7231952413996934955016) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11745222795) (lf 864791194952532022) (lf 9002893914660080746552) (lf 11745222795)) (node (lf 135802102669491) (lf 138546787024936) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 909832138022010900) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 111055640805388) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429659287) (lf 1117024662070427760) (lf 14429659287) (lf 14429659287)) (node (lf 516155) (lf 9150666020136072118318) (lf 516155) (lf 516155)) (node (lf 8121032807) (lf 882810542271004722) (lf 8121032807) (lf 8121032807)) (node (lf 3309875) (lf 6789203541226405904404) (lf 3309875) (lf 3309875))) (node (node (lf 1319063) (lf 702645110390882328) (lf 1319063) (lf 1319063)) (node (lf 113813212455051) (lf 918839883542921280) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255332435) (lf 134153237332076) (lf 8255332435) (lf 8255332435)) (node (lf 3309933) (lf 1098976173398310948) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11208417415) (lf 1135014318951071772) (lf 118759604289578) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 837755298235498524) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191327264458147414166) (lf 882810539452432392) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 8560181037701221892104) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715081) (lf 918839888039215168) (lf 1098997068683182136) (lf 10805715081)) (node (lf 66524279136309) (lf 1135012667535654952) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925349) (lf 105015708942372) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 1044942872669356044) (lf 3318163) (lf 3318163))) (node (node (lf 84122774184073) (lf 702640712344371216) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 981890277923356724) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 118760075100216) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 7305793440084505690132) (lf 3547567) (lf 3547567))) (node (node (lf 4362346525) (lf 9297942723055982067736) (lf 4362346525) (lf 4362346525)) (node (lf 7315497029) (lf 9298122889031309770816) (lf 7315497029) (lf 7315497029)) (node (lf 68727597867061) (lf 6124985639985762959368) (lf 68727597867061) (lf 68727597867061)) (node (lf 3449251) (lf 909835981346619428) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 107212047810576) (lf 828753594659717158) (lf 155659)) (node (lf 1368227) (lf 918817893310365720) (lf 1368227) (lf 1368227)) (node (lf 16174915729) (lf 1117004865827766348) (lf 16174915729) (lf 16174915729)) (node (lf 8121147447) (lf 118756382900232) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 138549404860456) (lf 134148204101674) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 981870486714220572) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1126021967331868874) (lf 105015708942348) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1007727) (lf 828743699054886924) (lf 1007727) (lf 1007727))) (node (node (lf 46732801122323) (lf 113262784577614) (lf 8560235114981610897478) (lf 46732801122323)) (node (lf 136901614297241) (lf 131948912312360) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852630117) (lf 1004403883113906214) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 747678904554389524) (lf 3375385) (lf 3375385))) (node (node (lf 7969822190145161576584) (lf 981863889644191760) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5839118407) (lf 131948912312372) (lf 5839118407) (lf 5839118407)) (node (lf 7449927727) (lf 1004418178912763974) (lf 7449927727) (lf 7449927727)) (node (lf 3162451) (lf 1098997066267262996) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1335443) (lf 89620398637080) (lf 9002839861568947552294) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 85767544438812) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1089990970954113218) (lf 131948912312404) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259515448) (lf 909801896485928968) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9887797112474236461060) (lf 105557613084724) (lf 1044953872751984690) (lf 9887797112474236461060)) (node (lf 64324987297813) (lf 95663149137960) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389402709) (lf 105013292859412) (lf 8389402709) (lf 8389402709)) (node (lf 1958079) (lf 115454224138252) (lf 1958079) (lf 1958079))) (node (node (lf 85772108734610) (lf 1135024764781297750) (lf 1044950569519480914) (lf 85772108734610)) (node (lf 1581243) (lf 864786792409727022) (lf 1581243) (lf 1581243)) (node (lf 6912794663) (lf 107764957872170) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 7453232284685629177876) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 1134986279256752144) (lf 1286173) (lf 1286173)) (node (lf 7046995977) (lf 1116992771199762486) (lf 7046995977) (lf 7046995977)) (node (lf 1657395039200723048) (lf 115461539594322) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539297) (lf 108856349114404) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221666949) (lf 864776894858919964) (lf 1044953871946678310) (lf 13221666949)) (node (lf 57728185999369) (lf 918820090991247388) (lf 57728185999369) (lf 57728185999369)) (node (lf 12617996332616565440534) (lf 105012487356424) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956185305) (lf 972878683709046792) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 13892968591) (lf 100066497658934) (lf 891813888537444408) (lf 13892968591)) (node (lf 135801968418983) (lf 100062001020968) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 122610043224084) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 1098976173398310924) (lf 17249018049) (lf 17249018049))) (node (node (lf 14429642887) (lf 684626311687372816) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 864791188308672564) (lf 1564859) (lf 1564859)) (node (lf 66528037642281) (lf 118760075051058) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 972875385979420692) (lf 3424567) (lf 3424567))) (node (node (lf 1269911) (lf 83566373699608) (lf 1269911) (lf 1269911)) (node (lf 8634058124478226456770) (lf 927847081992372288) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443662547) (lf 74769609359368) (lf 16443662547) (lf 16443662547)) (node (lf 3441009) (lf 945857082320945188) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1122313) (lf 13086654504) (lf 909834881834975274) (lf 1122313)) (node (lf 1071961176664227982) (lf 864776895999770652) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136903762043033) (lf 1004418174752014344) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980599003) (lf 972888579313844232) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422724115) (lf 107215269298240) (lf 972886384317087812) (lf 3422724115)) (node (lf 31339772715033) (lf 112156629106728) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 122608834625572) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 1044943972181000204) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507017) (lf 9150287701274697891856) (lf 119307280507017) (lf 119307280507017)) (node (lf 680003) (lf 1135012667535654964) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 105015709368376) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 8560172037099036901396) (lf 3293509) (lf 3293509))) (node (node (lf 6509830169) (lf 83568521281560) (lf 6509830169) (lf 6509830169)) (node (lf 13758980293) (lf 9298140903429819285568) (lf 13758980293) (lf 13758980293)) (node (lf 112434676557187077582389332) (lf 7231790284410349322248) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3219847) (lf 1098987168514752548) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 918823943845543952) (lf 6789203551122010554406) (lf 1106053)) (node (lf 10773132748219717271556) (lf 83569326850072) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16107815056) (lf 113256140800078) (lf 16107815056) (lf 16107815056)) (node (lf 16712130775) (lf 747672307753074696) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885902347) (lf 95668451049518) (lf 8560118010396182773810) (lf 2885902347)) (node (lf 1089971177395601554) (lf 1134992876326518812) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956382669815962) (lf 108864469516300) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 945837291111350284) (lf 2105595) (lf 2105595))) (node (node (lf 46732801187861) (lf 1135020366734786638) (lf 1044943972449714246) (lf 46732801187861)) (node (lf 1116998273120780440) (lf 1135039055815114792) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7852564517) (lf 945860936248999974) (lf 7852564517) (lf 7852564517)) (node (lf 3522841) (lf 882786895388770324) (lf 3522841) (lf 3522841))) (node (node (lf 3959660571) (lf 7527136352371890192400) (lf 3959660571) (lf 3959660571)) (node (lf 56630687948871) (lf 7527136373262611120182) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194319) (lf 122608834936902) (lf 16175194319) (lf 16175194319)) (node (lf 3342675) (lf 91262283989028) (lf 3342675) (lf 3342675)))) (node (node (node (lf 872488965) (lf 963859940656201752) (lf 972885282792177702) (lf 872488965)) (node (lf 1035923583015338118) (lf 1116978477548240924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8929206034056095482002) (lf 1135039055815114836) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554793) (lf 6789203534629336137736) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3154255887) (lf 10939433012) (lf 9003056040948131495986) (lf 3154255887)) (node (lf 31339772796951) (lf 105557411659816) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389402653) (lf 122605478952980) (lf 8389402653) (lf 8389402653)) (node (lf 8658067569) (lf 134148203511820) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237015) (lf 1117012567442522202) (lf 1099005866923688040) (lf 1237015)) (node (lf 16980074653) (lf 927837187193028654) (lf 16980074653) (lf 16980074653)) (node (lf 15638257831) (lf 122609640030250) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 747678909252026388) (lf 3162411) (lf 3162411))) (node (node (lf 87971467575444) (lf 1116971880478933008) (lf 87971467575444) (lf 87971467575444)) (node (lf 50033081294923) (lf 1116992771199860790) (lf 50033081294923) (lf 50033081294923)) (node (lf 17248952553) (lf 14497079404) (lf 17248952553) (lf 17248952553)) (node (lf 3309923) (lf 828760191729549348) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764803079) (lf 107212853379100) (lf 1098969576329019430) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 1080949679992504348) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 135804250415315) (lf 122604673597448) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360920) (lf 7453367386077380771848) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1224988445433233416) (lf 1116992774085738550) (lf 909828287046959160) (lf 1224988445433233416)) (node (lf 9076653869361651925158) (lf 102261024309288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 122605479493652) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 945857082320945164) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 684626314640162832) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187619047669792) (lf 1080963973643681844) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 136905372803303) (lf 105015306715186) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440955) (lf 7231952420594004721684) (lf 3440955) (lf 3440955))) (node (node (lf 1237135) (lf 927825091356852248) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 9298086860234290741312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 891787497707765768) (lf 16846315731) (lf 16846315731)) (node (lf 3539313) (lf 1098979471933243428) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1677860873) (lf 105564055535656) (lf 909835981346619434) (lf 1677860873)) (node (lf 16174817455) (lf 8855301932278463594524) (lf 16174817455) (lf 16174817455)) (node (lf 136354006220952) (lf 105012488142856) (lf 136354006220952) (lf 136354006220952)) (node (lf 16846250203) (lf 8560235080896750436360) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 105564055797824) (lf 909834884116725828) (lf 10403094675)) (node (lf 35737953542169) (lf 113255335444520) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 14497079332) (lf 1990891) (lf 1990891)) (node (lf 3260685) (lf 1044946171204288524) (lf 3260685) (lf 3260685))) (node (node (lf 119307817394325) (lf 819734300642836496) (lf 119307817394325) (lf 119307817394325)) (node (lf 1728707) (lf 1080976068271767604) (lf 1728707) (lf 1728707)) (node (lf 68727060930661) (lf 1004411581708681284) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457353) (lf 8560181044298291658772) (lf 3457353) (lf 3457353))) (node (node (lf 10805813401) (lf 1134990677303001112) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339913230) (lf 9150666030031676768320) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 112434676543674628493180980) (lf 972858892499451912) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3441023) (lf 111057922768932) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 981891930814890000) (lf 8560090982201348735014) (lf 1597573)) (node (lf 1368103) (lf 1080947480969609240) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 981902372551442516) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 7748380183268449107976) (lf 16577781975) (lf 16577781975))) (node (node (lf 111061010333835) (lf 1080971124630487086) (lf 8560172053591711318066) (lf 111061010333835)) (node (lf 31339638579221) (lf 9298140883638609985564) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510305309) (lf 122609640030220) (lf 6510305309) (lf 6510305309)) (node (lf 2105535) (lf 1098959680723648524) (lf 2105535) (lf 2105535))) (node (node (lf 83418980840616371656237074) (lf 10939531348) (lf 945866979670638666) (lf 83418980840616371656237074)) (node (lf 1531963) (lf 927837185984856110) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 1044940128051331110) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 118757188206612) (lf 3195173) (lf 3195173))) (node (node (lf 10537361547) (lf 8855301925681393827856) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575865442498) (lf 9150449851752004452406) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911055) (lf 1004418179181199434) (lf 16040911055) (lf 16040911055)) (node (lf 3490135) (lf 891803990382395428) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 1080971123154092056) (lf 8560181054193896308774) (lf 1409392645)) (node (lf 22542605918217) (lf 7527055294175667142684) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135158341) (lf 1135024762163822678) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775456441) (lf 972875385174114312) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956875) (lf 10939531316) (lf 7748515317645549535288) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 117653515960360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389238813) (lf 882810540257738772) (lf 8389238813) (lf 8389238813)) (node (lf 8658034785) (lf 118758396182540) (lf 8658034785) (lf 8658034785))) (node (node (lf 5838921751) (lf 136350381572192) (lf 5838921751) (lf 5838921751)) (node (lf 2072733) (lf 1135002771931168814) (lf 2072733) (lf 2072733)) (node (lf 16577781927) (lf 127558314950698) (lf 16577781927) (lf 16577781927)) (node (lf 3440943) (lf 882786895388819476) (lf 3440943) (lf 3440943))) (node (node (lf 221199) (lf 702645107438092312) (lf 221199) (lf 221199)) (node (lf 99740291233316286277107722) (lf 102261024522298) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990771) (lf 127556167499880) (lf 1990771) (lf 1990771)) (node (lf 3342697) (lf 945853783786012708) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208302727) (lf 107212853477404) (lf 1098976173398310954) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 819740899725983772) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116164807) (lf 122604673646600) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302006923448) (lf 882780301003620360) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 9731956873) (lf 107214866645050) (lf 945857084065988664) (lf 9731956873)) (node (lf 1515577) (lf 963875879145439272) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 12818137124) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 1098979471933243404) (lf 3252619) (lf 3252619))) (node (node (lf 10330428900450345598996) (lf 6420169578360718196752) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1581241) (lf 918839882200645684) (lf 1581241) (lf 1581241)) (node (lf 131957033582820) (lf 891817741928415288) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440961) (lf 972878684514353172) (lf 3440961) (lf 3440961))) (node (node (lf 1826959) (lf 1116976278524985368) (lf 1826959) (lf 1826959)) (node (lf 42336231399437) (lf 1116998268757901376) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 1044909887320064008) (lf 2007157) (lf 2007157)) (node (lf 3342709) (lf 118760409694244) (lf 3342709) (lf 3342709)))) (node (node (node (lf 84122371432583) (lf 13086916648) (lf 118760812396586) (lf 84122371432583)) (node (lf 1974417) (lf 918820091528314908) (lf 1974417) (lf 1974417)) (node (lf 6107586635) (lf 122605478772748) (lf 6107586635) (lf 6107586635)) (node (lf 8389566573) (lf 118756383490056) (lf 8389566573) (lf 8389566573))) (node (node (lf 14161207443) (lf 1116998271643877440) (lf 9002956971651933814852) (lf 14161207443)) (node (lf 66524279119897) (lf 119852807913512) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990819) (lf 12818677796) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 115455969345548) (lf 3440913) (lf 3440913))) (node (node (lf 101715631349897) (lf 981863889644093456) (lf 101715631349897) (lf 101715631349897)) (node (lf 97926681115943859833552900) (lf 119852807913524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13429788193594314408012) (lf 122610043617348) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3260747) (lf 909808495837659156) (lf 3260747) (lf 3260747))) (node (node (lf 12953329817) (lf 7527136356769936703512) (lf 12953329817) (lf 12953329817)) (node (lf 16040714439) (lf 981896874993287244) (lf 16040714439) (lf 16040714439)) (node (lf 1135043461982863588) (lf 747672307484622856) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 10939293748) (lf 1098993765584617508) (lf 10939293748) (lf 10939293748)))))) (node (node (node (node (node (lf 286725) (lf 107212047712272) (lf 1099005860212703268) (lf 286725)) (node (lf 319523) (lf 9150449835259330035736) (lf 319523) (lf 319523)) (node (lf 16174932173) (lf 981896875395989580) (lf 16174932173) (lf 16174932173)) (node (lf 138555110105316) (lf 891787497707962376) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 83572078723204) (lf 10939531304) (lf 14496399402) (lf 83572078723204)) (node (lf 63225878454323) (lf 9298077833243826683932) (lf 63225878454323) (lf 63225878454323)) (node (lf 120410684874907) (lf 12818137100) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 81366276538380) (lf 1056891) (lf 1056891))) (node (node (lf 1220629) (lf 981896882039767116) (lf 9003056050843736145988) (lf 1220629)) (node (lf 94300641405253634983526424) (lf 117654187327528) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 7852597349) (lf 860285396503117862) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 127550597431308) (lf 3277077) (lf 3277077))) (node (node (lf 7969714099905612644488) (lf 9297942718657935556624) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125357547602052) (lf 1080981565829988404) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584211047) (lf 1099000917779185732) (lf 7584211047) (lf 7584211047)) (node (lf 3457359) (lf 9002956945263654748180) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1204363) (lf 89620398538776) (lf 972878685722312742) (lf 1204363)) (node (lf 30239724199943) (lf 864776894657396764) (lf 30239724199943) (lf 30239724199943)) (node (lf 133605361377491) (lf 1080983764853276756) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 828737101985300488) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887797105876965343236) (lf 107214866432052) (lf 9002902918560800620594) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 864786790262095912) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107537437) (lf 12818677772) (lf 6107537437) (lf 6107537437)) (node (lf 2023663) (lf 107756703219724) (lf 2023663) (lf 2023663))) (node (node (lf 86321931657349) (lf 138551552344148) (lf 9003056054142271029322) (lf 86321931657349)) (node (lf 16845856923) (lf 7527136368864564609070) (lf 16845856923) (lf 16845856923)) (node (lf 7047274567) (lf 105015306240042) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 6567788569145960087572) (lf 3162407) (lf 3162407))) (node (node (lf 14698111115) (lf 981863889644453904) (lf 14698111115) (lf 14698111115)) (node (lf 7047012421) (lf 981884780365381686) (lf 7047012421) (lf 7047012421)) (node (lf 13577380161132323242088) (lf 122610043732050) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3473761) (lf 1098969576328445988) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630814725) (lf 837759151358033948) (lf 9002920926362240368678) (lf 4630814725)) (node (lf 31338833158153) (lf 9297942725255005323292) (lf 31338833158153) (lf 31338833158153)) (node (lf 7852433429) (lf 9298276037806919712880) (lf 7852433429) (lf 7852433429)) (node (lf 136905641238745) (lf 7305739390291907379208) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 13892706443) (lf 100066497560630) (lf 7748524324844804292664) (lf 13892706443)) (node (lf 101717107859607) (lf 864791188308672552) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 1004413777510744084) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 127550328487948) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282159251) (lf 1135039058432458864) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 9298239972726016966702) (lf 516151) (lf 516151)) (node (lf 66527500754985) (lf 1004410480989077554) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326259) (lf 7231925398996240449556) (lf 3326259) (lf 3326259))) (node (node (lf 1319055) (lf 702645111196188696) (lf 1319055) (lf 1319055)) (node (lf 129207314784459) (lf 8855355995265201438784) (lf 129207314784459) (lf 129207314784459)) (node (lf 7718199347) (lf 666607512983797768) (lf 7718199347) (lf 7718199347)) (node (lf 3342701) (lf 882806686598234148) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13355901063) (lf 107214061027368) (lf 1044936275599491114) (lf 13355901063)) (node (lf 11745419407) (lf 837755299040804892) (lf 11745419407) (lf 11745419407)) (node (lf 9076798002144061571222) (lf 1004410478170505224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 891787500258377736) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187977) (lf 927847087293972544) (lf 1044936275868319800) (lf 1187977)) (node (lf 35737953558569) (lf 112155823800360) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990885) (lf 107764957872164) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 107759387836428) (lf 3326211) (lf 3326211))) (node (node (lf 101715094462613) (lf 8043483056850111528976) (lf 101715094462613) (lf 101715094462613)) (node (lf 565315) (lf 105559559241780) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 122610043519032) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 7453367392674450538516) (lf 3178821) (lf 3178821))) (node (node (lf 6509830173) (lf 819738698689445912) (lf 6509830173) (lf 6509830173)) (node (lf 5167947789) (lf 981890278326222912) (lf 5167947789) (lf 5167947789)) (node (lf 66528306044981) (lf 666607514460258312) (lf 66528306044981) (lf 66528306044981)) (node (lf 3473785) (lf 118760543928356) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286739) (lf 819744752043212816) (lf 909818389160345638) (lf 286739)) (node (lf 1466531) (lf 9150503878454858579992) (lf 1466531) (lf 1466531)) (node (lf 16107815116) (lf 1135019264605683788) (lf 16107815116) (lf 16107815116)) (node (lf 7986667575) (lf 1044909887320260616) (lf 7986667575) (lf 7986667575))) (node (node (lf 1006739467) (lf 107214061076526) (lf 7231952437086679138354) (lf 1006739467)) (node (lf 102816619585683) (lf 85768350105628) (lf 102816619585683) (lf 102816619585683)) (node (lf 999919527894007962) (lf 122607894986764) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 974959) (lf 882786895388639244) (lf 974959) (lf 974959))) (node (node (lf 29139004497941) (lf 113260637192270) (lf 1044953874094161990) (lf 29139004497941)) (node (lf 136902151184537) (lf 136347495694376) (lf 136902151184537) (lf 136902151184537)) (node (lf 7315693637) (lf 882810541465698342) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 81366679322644) (lf 3424537) (lf 3424537))) (node (node (lf 7969822190145161560200) (lf 79171280076816) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 6912860231) (lf 136347495694388) (lf 6912860231) (lf 6912860231)) (node (lf 7449731119) (lf 122610043633734) (lf 7449731119) (lf 7449731119)) (node (lf 3227987) (lf 1044916484659019796) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1597587) (lf 878301993096364056) (lf 7305793449980110340134) (lf 1597587)) (node (lf 100617059360903) (lf 981870486713860124) (lf 100617059360903) (lf 100617059360903)) (node (lf 981902380672499858) (lf 136347495694420) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872496543863466164280) (lf 118756382949384) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1171471) (lf 112161125400628) (lf 118759202062386) (lf 1171471)) (node (lf 11363716797751741530132) (lf 963865983540641832) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510256157) (lf 122605478903828) (lf 6510256157) (lf 6510256157)) (node (lf 9445859000902036996286) (lf 14495809548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 83572884127876) (lf 119857706958938) (lf 9003056058540317540434) (lf 83572884127876)) (node (lf 16980123835) (lf 9150449847353957941294) (lf 16980123835) (lf 16980123835)) (node (lf 16040927463) (lf 122608700391466) (lf 16040927463) (lf 16040927463)) (node (lf 3424553) (lf 7748380189865518874644) (lf 3424553) (lf 3424553))) (node (node (lf 1946329101) (lf 981863890047156240) (lf 1946329101) (lf 1946329101)) (node (lf 180326886850568) (lf 1135007169977679926) (lf 180326886850568) (lf 180326886850568)) (node (lf 1657395039200706664) (lf 1099000918718709842) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162467) (lf 111055640805412) (lf 3162467) (lf 3162467)))) (node (node (node (lf 107762072748165) (lf 878307490923020316) (lf 1098997067475222566) (lf 107762072748165)) (node (lf 10920724715757726105608) (lf 85767544537116) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12618104422856248672278) (lf 860268901815189512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956185273) (lf 8560117987306438590472) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7600842263877932630150) (lf 107214598307894) (lf 9002902921859335503928) (lf 7600842263877932630150)) (node (lf 135801968418967) (lf 1116992771199516712) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827023) (lf 1044940126843371540) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 882806686598234124) (lf 17248952513) (lf 17248952513))) (node (node (lf 14429905047) (lf 7084234350616960499728) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 918834384642424884) (lf 1564855) (lf 1564855)) (node (lf 7584161833) (lf 122610043469874) (lf 7584161833) (lf 7584161833)) (node (lf 3506487) (lf 8560090972305744085012) (lf 3506487) (lf 3506487))) (node (node (lf 1269903) (lf 819738698689347608) (lf 1269903) (lf 1269903)) (node (lf 8043708269824413548682) (lf 8043708263219759530048) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443662515) (lf 801715503818178568) (lf 16443662515) (lf 16443662515)) (node (lf 3457393) (lf 118759604289572) (lf 3457393) (lf 3457393)))) (node (node (node (lf 22541666164743) (lf 100066497314856) (lf 118760409694250) (lf 22541666164743)) (node (lf 1581231) (lf 7896071240443822080028) (lf 1581231) (lf 1581231)) (node (lf 16644776150) (lf 122610043125768) (lf 16644776150) (lf 16644776150)) (node (lf 16980598971) (lf 8560199052099731406856) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570207763) (lf 963875884313002048) (lf 891820485607211076) (lf 5570207763)) (node (lf 66524279136297) (lf 1080976068271767592) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 111063492804644) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 1098987168514752524) (lf 3178765) (lf 3178765))) (node (node (lf 119309428007063) (lf 9297861653864642740240) (lf 119309428007063) (lf 119309428007063)) (node (lf 1614019) (lf 112155823800372) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 1098983324787834936) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 882786898073387028) (lf 3342661) (lf 3342661))) (node (node (lf 4362346513) (lf 83569326587928) (lf 4362346513) (lf 4362346513)) (node (lf 13758972100) (lf 1080969471202164800) (lf 13758972100) (lf 13758972100)) (node (lf 112434676557187077582389300) (lf 7305577260705321746440) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3539325) (lf 945866977925742628) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 927831143100301328) (lf 7231925408891845099558) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1080947480969510936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16107798672) (lf 1080977167783559246) (lf 16107798672) (lf 16107798672)) (node (lf 16712130743) (lf 6789149491433807593480) (lf 16712130743) (lf 16712130743))) (node (node (lf 5033517067) (lf 107214061338670) (lf 9002839868166017318962) (lf 5033517067)) (node (lf 1089973376418857106) (lf 8043744272225569259548) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510305365) (lf 122608834625548) (lf 6510305365) (lf 6510305365)) (node (lf 2105591) (lf 118757188075532) (lf 2105591) (lf 2105591))) (node (node (lf 46732801122309) (lf 117660831105108) (lf 9003056051943247773766) (lf 46732801122309)) (node (lf 136351858475160) (lf 1135043453861691432) (lf 136351858475160) (lf 136351858475160)) (node (lf 6778560549) (lf 1004418176765280294) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 891794094777729044) (lf 3359007) (lf 3359007))) (node (node (lf 3959644179) (lf 864770298930003984) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 864791189650931766) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194287) (lf 1098987173548294214) (lf 16175194287) (lf 16175194287)) (node (lf 3359063) (lf 801731996492808228) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 963877532842246168) (lf 8560172046994641551398) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1134992876326158364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5704933445) (lf 981902372954128470) (lf 5704933445) (lf 5704933445)) (node (lf 136905775554777) (lf 7231925392399170682888) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5301739535) (lf 117658683621428) (lf 1098976173398786098) (lf 5301739535)) (node (lf 65424767508531) (lf 112155286732840) (lf 65424767508531) (lf 65424767508531)) (node (lf 8389304397) (lf 1004400583371014164) (lf 8389304397) (lf 8389304397)) (node (lf 8658067553) (lf 801731996492808204) (lf 8658067553) (lf 8658067553))) (node (node (lf 1677910035) (lf 1135026965952036954) (lf 134154915053676) (lf 1677910035)) (node (lf 1581213) (lf 9298086850338686091310) (lf 1581213) (lf 1581213)) (node (lf 16040911047) (lf 14497079338) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 9002758786880050085908) (lf 3309867) (lf 3309867))) (node (node (lf 270359) (lf 1134986279256850448) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 1135007169977778230) (lf 50033081278475) (lf 50033081278475)) (node (lf 17248952553) (lf 14967046252) (lf 17248952553) (lf 17248952553)) (node (lf 3342691) (lf 882803388063301668) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4765048839) (lf 981874339434151964) (lf 828760191729549354) (lf 4765048839)) (node (lf 32438747488267) (lf 1116978477548339228) (lf 32438747488267) (lf 32438747488267)) (node (lf 119311441748119) (lf 860278797419986952) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360888) (lf 7748515291257270468616) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1224996691971784716) (lf 1135007172595253302) (lf 9002920936257845018680) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 918839882200645672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 1099000914557960212) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 118759604289548) (lf 3195139) (lf 3195139))) (node (node (lf 31337759285257) (lf 8855121781696298680336) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441222253865320504) (lf 1116992771199516724) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 136905372803301) (lf 1099000916571226162) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506491) (lf 7305739396888977145876) (lf 3506491) (lf 3506491))) (node (node (lf 1564823) (lf 83568521183256) (lf 1564823) (lf 1564823)) (node (lf 1679437) (lf 981890277923520576) (lf 1679437) (lf 1679437)) (node (lf 16846315699) (lf 909801896485683208) (lf 16846315699) (lf 16846315699)) (node (lf 3178869) (lf 891820483057057828) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2751602697) (lf 112163272884264) (lf 1044943972181000234) (lf 2751602697)) (node (lf 16174669969) (lf 9150449837458353291292) (lf 16174669969) (lf 16174669969)) (node (lf 136354006220952) (lf 122604674187272) (lf 136354006220952) (lf 136354006220952)) (node (lf 16846119099) (lf 945830695786921992) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 105559559266368) (lf 9002920942854914785348) (lf 12013707411)) (node (lf 66524816023605) (lf 113256140750888) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925315) (lf 14967046180) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 111057922768908) (lf 3293453) (lf 3293453))) (node (node (lf 101715094446217) (lf 864770297587630096) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 1135019264605519924) (lf 1613893) (lf 1613893)) (node (lf 68727060930637) (lf 1004413780731969604) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539273) (lf 891794097328144404) (lf 3539273) (lf 3539273))) (node (node (lf 10805813393) (lf 7084369463003828371480) (lf 10805813393) (lf 10805813393)) (node (lf 13893198023) (lf 9298239982621621616704) (lf 13893198023) (lf 13893198023)) (node (lf 112434676557187076642734132) (lf 8559955857719852957704) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3473791) (lf 1098989367538040868) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138823) (lf 89619862126608) (lf 801732000385220646) (lf 1138823)) (node (lf 30239724216359) (lf 1116976278525444120) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020456222141603906) (lf 117654187327572) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 972868788104249352) (lf 16577781943) (lf 16577781943))) (node (node (lf 42333143932939) (lf 1135002774548742190) (lf 882803390747803698) (lf 42333143932939)) (node (lf 64325255864371) (lf 1116978477548699676) (lf 64325255864371) (lf 64325255864371)) (node (lf 6107603021) (lf 14497079308) (lf 6107603021) (lf 6107603021)) (node (lf 2056439) (lf 91262015537164) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840614172431630340) (lf 13087014996) (lf 9002956974950468698186) (lf 83418980840614172431630340)) (node (lf 11585104751532957909018) (lf 95663149187118) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134155989721284) (lf 1044957720237375526) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227941) (lf 1044916484390027284) (lf 3227941) (lf 3227941))) (node (node (lf 12550643867) (lf 9150449830861283524624) (lf 12550643867) (lf 12550643867)) (node (lf 963883583311200390) (lf 9298023804341949300790) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911023) (lf 122610043666506) (lf 16040911023) (lf 16040911023)) (node (lf 3178845) (lf 909818389160312868) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2483134469) (lf 89620666974236) (lf 9002902911963730853926) (lf 2483134469)) (node (lf 57727112241189) (lf 7600842270470639566876) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734814781461) (lf 1135026961187078234) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 8560090965708674318344) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731956871) (lf 13087014964) (lf 972885284000137272) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 119852807651368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492371139302883356) (lf 1004410478975811604) (lf 12839492371139302883356) (lf 12839492371139302883356)) (node (lf 8658034753) (lf 1044926379994693644) (lf 8658034753) (lf 8658034753))) (node (node (lf 10268893331) (lf 136352529055840) (lf 10268893331) (lf 10268893331)) (node (lf 138551351525532) (lf 1080959575597514798) (lf 138551351525532) (lf 138551351525532)) (node (lf 15503777959) (lf 14966161450) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 909808493555695636) (lf 3506479) (lf 3506479))) (node (node (lf 188431) (lf 6420169582758764707864) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 1135009369000935482) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 127558314983528) (lf 7852679251) (lf 7852679251)) (node (lf 3178861) (lf 118759201587236) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355786375) (lf 1080953531236483100) (lf 882806686598234154) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 819740900531290140) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 118211661586583) (lf 860285394489851912) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854496202495295672) (lf 9002893888271801679880) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 9731956873) (lf 102265520914490) (lf 9002956965054864048184) (lf 9731956873)) (node (lf 35737953558581) (lf 105559559241768) (lf 35737953558581) (lf 35737953558581)) (node (lf 942115) (lf 14965620772) (lf 942115) (lf 942115)) (node (lf 3260675) (lf 891820483057057804) (lf 3260675) (lf 3260675))) (node (node (lf 10330428896601853558792) (lf 702640710196887568) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17248559289) (lf 927847081589604404) (lf 17248559289) (lf 17248559289)) (node (lf 136355080093924) (lf 1004411580903374904) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473729) (lf 8560117993903508357140) (lf 3473729) (lf 3473729))) (node (node (lf 8191210140627507527822) (lf 1134990677302902808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315497035) (lf 1135012667535818816) (lf 7315497035) (lf 7315497035)) (node (lf 66528306159669) (lf 74774038544392) (lf 66528306159669) (lf 66528306159669)) (node (lf 3252619) (lf 1044942872669356068) (lf 3252619) (lf 3252619)))) (node (node (node (lf 84122371432581) (lf 117658683621416) (lf 1044946171204288554) (lf 84122371432581)) (node (lf 16174817425) (lf 7896125283639350624284) (lf 16174817425) (lf 16174817425)) (node (lf 6107586587) (lf 12818087948) (lf 6107586587) (lf 6107586587)) (node (lf 14020102025499227619436) (lf 1098997065461956616) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12013756563) (lf 1135012670153392192) (lf 1044953873959944260) (lf 12013756563)) (node (lf 35737953443865) (lf 6443139112) (lf 35737953443865) (lf 35737953443865)) (node (lf 1597603) (lf 134153237332004) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 1098993765584617484) (lf 3457297) (lf 3457297))) (node (node (lf 119307817394313) (lf 79171279978512) (lf 119307817394313) (lf 119307817394313)) (node (lf 125907840311429) (lf 6443139124) (lf 125907840311429) (lf 125907840311429)) (node (lf 13429788191944845590604) (lf 1044942878508122180) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293515) (lf 9002920916466635718676) (lf 3293515) (lf 3293515))) (node (node (lf 12953329809) (lf 864774696976515096) (lf 12953329809) (lf 12953329809)) (node (lf 13893165199) (lf 112156629172300) (lf 13893165199) (lf 13893165199)) (node (lf 1135043461982863588) (lf 74769609555976) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 878285499884830736) (lf 127557845188644) (lf 878285499884830736) (lf 878285499884830736)))))) (node (node (node (node (node (lf 548869) (lf 878297594512916496) (lf 134148204101668) (lf 548869)) (node (lf 352291) (lf 9298023787849274884120) (lf 352291) (lf 352291)) (node (lf 13893214353) (lf 9298140910026889052236) (lf 13893214353) (lf 13893214353)) (node (lf 2023543) (lf 909801896485879816) (lf 2023543) (lf 2023543))) (node (node (lf 83572548509830) (lf 13087014952) (lf 127550597431338) (lf 83572548509830)) (node (lf 32439284424723) (lf 927827291588378652) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407855771) (lf 105015306240012) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056887) (lf 747678904554258444) (lf 1056887) (lf 1056887))) (node (node (lf 29138736029715) (lf 112163273048140) (lf 1098986069003436100) (lf 29138736029715)) (node (lf 106115288719513) (lf 119853210615848) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047258181) (lf 1004400584578973734) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 1099005860212703244) (lf 3293461) (lf 3293461))) (node (node (lf 7969822190145161576596) (lf 864770297587728400) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1026932878448541828) (lf 119853210615860) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 1044953870738718740) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335435) (lf 107212584583192) (lf 8560118003799113007142) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 918820090991149084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 133605092909203) (lf 1117012562409111636) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515496) (lf 882780298319052808) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9887797112474236461066) (lf 105557411659811) (lf 9002920932959310135346) (lf 9887797112474236461066)) (node (lf 64325255864357) (lf 918829986595848232) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389353501) (lf 134153237331980) (lf 8389353501) (lf 8389353501)) (node (lf 2023647) (lf 108856349065228) (lf 2023647) (lf 2023647))) (node (node (lf 702645114753925252) (lf 117660831187030) (lf 1098989367538319434) (lf 702645114753925252)) (node (lf 138001260109979) (lf 864786791604420654) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 105015708942378) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 6789149498030877360148) (lf 3211559) (lf 3211559))) (node (node (lf 14698373275) (lf 79171280338960) (lf 14698373275) (lf 14698373275)) (node (lf 4765294601) (lf 100062001266742) (lf 4765294601) (lf 4765294601)) (node (lf 1657386792662171752) (lf 1044950575089516626) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3490145) (lf 97859890659364) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000343173) (lf 864776894657355804) (lf 972892979373686822) (lf 10000343173)) (node (lf 57728185999397) (lf 819740897712701468) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327135043605) (lf 122606687084582) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238713) (lf 7453313342881852227592) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745222791) (lf 107214598209590) (lf 972886383511781432) (lf 11745222791)) (node (lf 135802102669479) (lf 918834384642424872) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 1004418175557320724) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 828760191729549324) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429642899) (lf 5756068777307456864272) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 9298276001523035996206) (lf 516143) (lf 516143)) (node (lf 7047274537) (lf 1004411580500721714) (lf 7047274537) (lf 7047274537)) (node (lf 3424565) (lf 7305712375291212873748) (lf 3424565) (lf 3424565))) (node (node (lf 1564833) (lf 8855139800492854706200) (lf 1564833) (lf 1564833)) (node (lf 120410282221707) (lf 9150503900445091135552) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577896691) (lf 74769206706184) (lf 16577896691) (lf 16577896691)) (node (lf 3285391) (lf 891813885987192868) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 10939170856) (lf 1098979471933243434) (lf 13356032135)) (node (lf 16040452263) (lf 7527136358968959959068) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061472918) (lf 891817738707189768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 9002902895471056437256) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319057) (lf 927848738507571264) (lf 9003056044246666379320) (lf 1319057)) (node (lf 35737953558553) (lf 963882476215304232) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 122608700391460) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1098986069003108364) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507029) (lf 702640713149677584) (lf 119307280507029) (lf 119307280507029)) (node (lf 581699) (lf 1080969471201902644) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 1044940129259290680) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 7748515297854340235284) (lf 3227973) (lf 3227973))) (node (node (lf 2214797329) (lf 864774695634239512) (lf 2214797329) (lf 2214797329)) (node (lf 59928551661581) (lf 8855419045659984740416) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528305913909) (lf 6567707497755597504520) (lf 66528305913909) (lf 66528305913909)) (node (lf 3539321) (lf 1044943972181000228) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 878301992559493136) (lf 1044926379994726438) (lf 548883)) (node (lf 29139809902597) (lf 9298077831044803428376) (lf 29139809902597) (lf 29139809902597)) (node (lf 13826097296) (lf 9150666036628746534988) (lf 13826097296) (lf 13826097296)) (node (lf 16712130803) (lf 74774038741000) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885787659) (lf 864786796906020910) (lf 7305739413381651562546) (lf 2885787659)) (node (lf 837769598262853778) (lf 1080949679992766492) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1126021967331868826) (lf 107764957872140) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 974943) (lf 891794094777597964) (lf 974943) (lf 974943))) (node (node (lf 46731190542357) (lf 113262784675918) (lf 118760544239686) (lf 46731190542357)) (node (lf 105565532897432) (lf 138546787385384) (lf 105565532897432) (lf 105565532897432)) (node (lf 7315693605) (lf 1004410480183771174) (lf 7315693605) (lf 7315693605)) (node (lf 3473689) (lf 801722100888141844) (lf 3473689) (lf 3473689))) (node (node (lf 1269787) (lf 819734303461523472) (lf 1269787) (lf 1269787)) (node (lf 6912925767) (lf 138546787385396) (lf 6912925767) (lf 6912925767)) (node (lf 16175194347) (lf 1044943978019749958) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 9003056024455457079316) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7158066364012550996100) (lf 864780748853870616) (lf 7453367402570055188518) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 85768349745180) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089988771729391762) (lf 138546787385428) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710259417144) (lf 1044909887320309768) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1140973579) (lf 113260637044788) (lf 1098997068280528946) (lf 1140973579)) (node (lf 1499191) (lf 95663954444328) (lf 1499191) (lf 1499191)) (node (lf 8389402701) (lf 860278798225293332) (lf 8389402701) (lf 8389402701)) (node (lf 2105473) (lf 127550328438796) (lf 2105473) (lf 2105473))) (node (node (lf 85771907383428) (lf 119859854442586) (lf 1098993765584830546) (lf 85771907383428)) (node (lf 1532061) (lf 9298023799943902789678) (lf 1532061) (lf 1532061)) (node (lf 16577798375) (lf 122608834625578) (lf 16577798375) (lf 16577798375)) (node (lf 3457321) (lf 972868788909555732) (lf 3457321) (lf 3457321))) (node (node (lf 10537361557) (lf 9298140877041540218896) (lf 10537361557) (lf 10537361557)) (node (lf 180326886834184) (lf 981884780768084022) (lf 180326886834184) (lf 180326886834184)) (node (lf 16175194345) (lf 127557845901416) (lf 16175194345) (lf 16175194345)) (node (lf 3228003) (lf 127550328487972) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1105927) (lf 927831143905607708) (lf 1044926380263669798) (lf 1105927)) (node (lf 10920940896786378440740) (lf 981870486713958428) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12618104422856248573974) (lf 1004384089891045384) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956054201) (lf 828737105475076104) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187857) (lf 1080963977066709046) (lf 972888582535069752) (lf 1187857)) (node (lf 135801968320663) (lf 1135007169977434152) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585337444088922144) (lf 1044957719029415956) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1157563659344281792) (lf 891813885987192844) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1253401) (lf 7526956208386795044880) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 100061195714612) (lf 1564847) (lf 1564847)) (node (lf 8121032745) (lf 1044940128856637490) (lf 8121032745) (lf 8121032745)) (node (lf 3277113) (lf 801722104780570644) (lf 3277113) (lf 3277113))) (node (node (lf 1564827) (lf 864774695634141208) (lf 1564827) (lf 1564827)) (node (lf 8634004080183119200394) (lf 927847082797678656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577880275) (lf 828737101985054728) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 1044936275599491108) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1677795335) (lf 107214597963816) (lf 1044942872669356074) (lf 1677795335)) (node (lf 1433745) (lf 8043645193033766928412) (lf 1433745) (lf 1433745)) (node (lf 14564376728) (lf 1044940126038065160) (lf 14564376728) (lf 14564376728)) (node (lf 16846315739) (lf 909801898767892488) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 981891934036115520) (lf 9002902928456405270596) (lf 5570453523)) (node (lf 66524279136281) (lf 1117004865827602472) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 115461539381284) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 945866977925742604) (lf 3195149) (lf 3195149))) (node (node (lf 88520954912905) (lf 783705503087001616) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630403) (lf 981896874993221684) (lf 1630403) (lf 1630403)) (node (lf 137454927306954) (lf 1099000916973879352) (lf 137454927306954) (lf 137454927306954)) (node (lf 3162439) (lf 9002893894868871446548) (lf 3162439) (lf 3162439))) (node (node (lf 6509830161) (lf 1080947480969248792) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 1116998268757999680) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582258228) (lf 7453151213295266594824) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3359103) (lf 118760812396580) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 89619862028304) (lf 7748434242956652068902) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1134990677303263256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728595) (lf 1117005965339394126) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 7231871349203642138632) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624270987) (lf 95668451147822) (lf 7305793456577180106802) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 963856088607408156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510305357) (lf 111063492804620) (lf 6510305357) (lf 6510305357)) (node (lf 2105583) (lf 1044916484389896204) (lf 2105583) (lf 2105583))) (node (node (lf 83417800140907063963435012) (lf 119857706909780) (lf 1098987168515063878) (lf 83417800140907063963435012)) (node (lf 1116998273120780440) (lf 819750793317351470) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16443580645) (lf 118760074952742) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 909808493555646484) (lf 3490079) (lf 3490079))) (node (node (lf 6107389979) (lf 8043645186436697161744) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 8043645207327418089526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943823) (lf 1099000917913403462) (lf 16040943823) (lf 16040943823)) (node (lf 3424599) (lf 828753594659684388) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 89620398997528) (lf 9002893904764476096550) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 783712100559470620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7852433491) (lf 9298140915524447191126) (lf 7852433491) (lf 7852433491)) (node (lf 136905775554745) (lf 7305712368694143107080) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3154239499) (lf 117660831105076) (lf 7305793459875714990136) (lf 3154239499)) (node (lf 65424633258023) (lf 113254932578344) (lf 65424633258023) (lf 65424633258023)) (node (lf 5704884253) (lf 860288693830090772) (lf 5704884253) (lf 5704884253)) (node (lf 8658067521) (lf 828753594659684364) (lf 8658067521) (lf 8658067521))) (node (node (lf 3691192343) (lf 131952334995552) (lf 1099005860212736104) (lf 3691192343)) (node (lf 2072769) (lf 95663954755630) (lf 2072769) (lf 2072769)) (node (lf 16040911015) (lf 14967046186) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 801722100888190996) (lf 3326251) (lf 3326251))) (node (node (lf 270351) (lf 9150666003643397701648) (lf 270351) (lf 270351)) (node (lf 99739700883462732043010058) (lf 918836584202731578) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974505) (lf 134154915668084) (lf 1974505) (lf 1974505)) (node (lf 3211625) (lf 891810587452260388) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9597689991) (lf 981891931620196380) (lf 909824986230177834) (lf 9597689991)) (node (lf 58827831894059) (lf 1134992876326256668) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804250415303) (lf 1004393985495842824) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 972885280778911752) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1224996691971784712) (lf 864793393975787578) (lf 972892980581646392) (lf 1224996691971784712)) (node (lf 9076653869361651826838) (lf 927847081589604392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 105014500835364) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 1044936275599491084) (lf 3219847) (lf 3219847))) (node (node (lf 84626873552489231146975240) (lf 9297843639466133225488) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705568800) (lf 102260219002932) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1117024664621465828) (lf 882810542673657912) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3350935) (lf 7453313349478921994260) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 83569326489624) (lf 1826967) (lf 1826967)) (node (lf 5167996997) (lf 105559559405632) (lf 5167996997) (lf 5167996997)) (node (lf 16309182643) (lf 945830694041518088) (lf 16309182643) (lf 16309182643)) (node (lf 3277173) (lf 909834881834975268) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2751668233) (lf 113262784528424) (lf 1098987168514752554) (lf 2751668233)) (node (lf 1581201) (lf 9298023790048298139676) (lf 1581201) (lf 1581201)) (node (lf 16644776088) (lf 1098983321566609416) (lf 16644776088) (lf 16644776088)) (node (lf 9298289549712696230074) (lf 9002956938666584981512) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 107215269396544) (lf 972892981386952772) (lf 14161191059)) (node (lf 31339638497305) (lf 1135020364117164072) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925283) (lf 127556167467044) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 1098989367538040844) (lf 3326221) (lf 3326221))) (node (node (lf 119307280490633) (lf 918813493921382416) (lf 119307280490633) (lf 119307280490633)) (node (lf 5704884293) (lf 113256140750900) (lf 5704884293) (lf 5704884293)) (node (lf 110016824881924623630630988) (lf 945863686705791044) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162443) (lf 9002902902068126203924) (lf 3162443) (lf 3162443))) (node (node (lf 12953329821) (lf 819738700702728216) (lf 12953329821) (lf 12953329821)) (node (lf 16040714443) (lf 9298276011418640646208) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028083) (lf 666607518889443336) (lf 139104933028083) (lf 139104933028083)) (node (lf 3506559) (lf 118761349333028) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 107212048171024) (lf 9002812839971183280166) (lf 1204359)) (node (lf 25841275035655) (lf 783712100156768284) (lf 25841275035655) (lf 25841275035655)) (node (lf 102157552558725185994768402) (lf 1080981565829988436) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 8560036922513145774088) (lf 16577650871) (lf 16577650871))) (node (node (lf 42333143965709) (lf 100066497314868) (lf 9002893911361545863218) (lf 42333143965709)) (node (lf 29140480991253) (lf 1134992876326617116) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389353557) (lf 14967046156) (lf 8389353557) (lf 8389353557)) (node (lf 2056431) (lf 2818867212) (lf 2056431) (lf 2056431))) (node (node (lf 83418980840616371454885892) (lf 131952334995540) (lf 1044953874362597450) (lf 83418980840616371454885892)) (node (lf 11585104751532957843482) (lf 95663954493486) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892455) (lf 105014501408806) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 81371108507668) (lf 3260709) (lf 3260709))) (node (node (lf 14698127515) (lf 9298023783451228373008) (lf 14698127515) (lf 14698127515)) (node (lf 1035941177349128326) (lf 918834385179476022) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040714415) (lf 1044957722653294666) (lf 16040714415) (lf 16040714415)) (node (lf 3318163) (lf 118758396182564) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 783715955829489692) (lf 7748542329347709157414) (lf 4630618117)) (node (lf 31338833174537) (lf 783712102706954268) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135158293) (lf 1117024657037197408) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283625) (lf 801715507710803976) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11745239183) (lf 138549404860468) (lf 8560172056890246201400) (lf 11745239183)) (node (lf 101717107957927) (lf 6442876968) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 891817739512496148) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 1098969576328445964) (lf 8657969249) (lf 8657969249))) (node (node (lf 10268893319) (lf 138549404860512) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 1116988373153349678) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 134155384815658) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 1044916484390076436) (lf 3162419) (lf 3162419))) (node (node (lf 86441664369572614215221262) (lf 7084252369413516525592) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410416455883) (lf 981886979791339578) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679219) (lf 1099005865245966440) (lf 7852679219) (lf 7852679219)) (node (lf 3244397) (lf 1044932977064558628) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208351879) (lf 1116982328255512604) (lf 909828284765110314) (lf 11208351879)) (node (lf 1433647) (lf 9150404801462079504412) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 860288693024784392) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 7453376393276635529224) (lf 2056315) (lf 2056315))) (node (node (lf 1187983) (lf 107214866743354) (lf 1044953873154637880) (lf 1187983)) (node (lf 31339772813353) (lf 1080969471201902632) (lf 31339772813353) (lf 31339772813353)) (node (lf 106994141370981130044981282) (lf 105015306240036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 909834881834975244) (lf 3285391) (lf 3285391))) (node (node (lf 10330428900450345598984) (lf 7084252365015470014480) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581217) (lf 105558753935412) (lf 1581217) (lf 1581217)) (node (lf 136355549880550) (lf 945860937456959544) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506497) (lf 828743702544842772) (lf 3506497) (lf 3506497))) (node (node (lf 2214830105) (lf 783709903683698712) (lf 2214830105) (lf 2214830105)) (node (lf 5167996941) (lf 8043744292016778559552) (lf 5167996941) (lf 5167996941)) (node (lf 68727329415221) (lf 1098953083653816328) (lf 68727329415221) (lf 68727329415221)) (node (lf 3375481) (lf 107759387836452) (lf 3375481) (lf 3375481)))) (node (node (node (lf 684626317392527492) (lf 117660831105064) (lf 111057922768938) (lf 684626317392527492)) (node (lf 131954281660560) (lf 8043699236229295472668) (lf 131954281660560) (lf 131954281660560)) (node (lf 8255135819) (lf 14965571596) (lf 8255135819) (lf 8255135819)) (node (lf 16980599029) (lf 1044909887589253128) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161240211) (lf 1135014321366990912) (lf 118760410021956) (lf 14161240211)) (node (lf 66524816023593) (lf 131948912214056) (lf 66524816023593) (lf 66524816023593)) (node (lf 8929278100447367282850) (lf 134155384815652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 127557845188620) (lf 3490065) (lf 3490065))) (node (node (lf 119309428072601) (lf 1116971880478474256) (lf 119309428072601) (lf 119309428072601)) (node (lf 125358017388738) (lf 131948912214068) (lf 125358017388738) (lf 125358017388738)) (node (lf 13429788193594314358860) (lf 1044957722250641476) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3342667) (lf 972892978165727252) (lf 3342667) (lf 3342667))) (node (node (lf 864779649611399312) (lf 8043645190834743672856) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 16040714383) (lf 1080976068271833164) (lf 16040714383) (lf 16040714383)) (node (lf 138555110105330) (lf 801715503818375176) (lf 138555110105330) (lf 138555110105330)) (node (lf 734172510832263184) (lf 14496399396) (lf 734172510832263184) (lf 734172510832263184)))))))
set_option maxRecDepth 524288 in
private def p33712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146485e851721c2177c76a46598cda1ab226ec65d0d2a196222dc6c70d050e068cb871c84330eac85e4215849244fa014c0291c963b5401990630eee438c2808fcd21c209242b3913f0e3a1b6c3df816f8cf60fa42be40298eee438c27484e709ca13846b18215003a0094045821909b2136c26e85bd0b7e435c8488029217a3f3487090631daa00f40b787190da61c94399825d07020c6c8128297047a0abc1158055218e0e8422e845b05ad00a610a802907ca3b5210cd0e104323f32371c4e709c20e7a10cc2150eee150428e919104311b7e3de87e90f5908662a087770a3a438c28090cf1daa00f410c902507021ccc369871902de46a415090908703085483185670406022c00e84e909c2096c12f82328433085476a803d20c6159c2a087770a3a080c00e80150a02139c2708527047a44fc38c86d30f5a137c1b390c7073e0f0c1c042158eee438c10a84e909ce3f348c586e3217a012401791af23563d6c02090e10406140410c871f0dbe1f5c8d651af8b7a16fc86b8101212146b633d84450be546ae8318fcd04061ddc871821509d2139c8c586e3217a012401780f5212216fc074850121c246ac38c86d30e7e0a2c15780f721ae1eb41b584e10ace137c2938235204946ae76a91a9840600f410c51a78aca15e28c5c4e909ce0aac1508f5b2122011c07a802e8dc71b8c10a84e709c20e94863839f07ea3b541ed90ce8dc73f34022836504061ddc87191a7008e3d6c8c5876b0dc61c848c351a79f9a011410a877721c6140427484e7005e469c3b586e30e4201141018219230e0a847ad80f52121469e1b2918b06f63d6c21d80f721ad468e2b38578842b08547e6803d1da946763b391978fba1efa10ad19700b6409410285011f9a08f410a51979f9a007c027805d218e438438c86d30f5a1ccc392805b204a081429283670eee438c28084e909ca08f411582af20c6159c26f85bf21220a5c18d825d011e3b528cad1970e651dde7e6851b217a01141b290e10a02139c27083a50756431c725805d073e0fbc1fa90cf07b215948ca90630aca02541dc913f0eee153436987bd0af1466e1f38ed4a32b1c6436987770a3642f41b2851721be139c2709195219e0f641d283ab218e392c02e839f07de0ee40488ed4a32b146c85e851721be139c27083a50756431c72583f500ba0e7a8c9c6df0fae17ca0b7c51921be080c28084e909ce13942708d631aca461c89f8f5b049208f402580f51c96409414a829300b60b241198321005e030c0ee81b102de049a2efcfcd007a438c101850109d213941b2837507ce14748c985df230e08648488f5b01ea0a5418d9063011e159c12e87330da61d943de837b0bd215f28c9c3e706ca140439086e30ed6466a2efc2090a02145c7e690e3054208621c6c61f029a0b52014c029219e46543b586e30e421d9c36d86f11daa468c280808b23260292014d1a306ca1404270808b005200748ce87650ece1dac36986db0dc61ddc3d687bf0e42469c86f85171f9a438487182030aca15f410c83b90bbe0fbc26f839f071a431a8d3c01d002a0eac72591a581ca020a8d1c03f1da946761b2850109c2022c014801d233a438c28b90e121be3f342b283a5218e0e7c1f783b90eee1b4c38c87bd234344fc8cfc54d0af146761b28501233711041bd5199840608628cac3650a023b5401f837b232a431c1d290df0a2e1104871519589c200a400e9194a32f1fa43b251939daa00fc8318207232608547e6519587ea0e7a8c9c0cf003a005403a80831c954646870856506d2146c871850109ca022c01480251daa0f8433d916f0f7a1b4c3bb83bb08f211ec21890d6a31f007400a8082a31b1ddc3f4871882c705bc0b181dca3171444021844706f5462621f80ed023d461e28982ab0431461630f814d08c9460e08f91818e3e1c163e38704a2ff02a48bec7770fd21bb28bdc6330c7e1ab2098c1ad07d202aa095c66b091d022609880170255021e0448013010d15fe31c864b0d5915ee29982c500c608d2269c57f09a615ea8b7c56507ba15f2079c0f301e207728a4c4cd0b3e100a395c20d2291001e003800122dd1b9e373872aa2f31fc43e451778fd21dda1c3c36d070d1dbe369876ea2c70db48b151758fd21cca8b9c36d070145c61ad8318a2d7159c8b54005800a00042b3825a8f6f050c0ee478f8dbe1e3a36bc6d70f6d1d0636f8740a2df15941dc516d8ef21f743c6516b8f7a15f28b4c3b90efa1cd28aec039006e00cc018915922b9459e2be91658eee1fa43de47278fd61c9a8b1c51b070d45862db855aa2bf03d4097477d8dc61df28aecea522b70db41c251599d4a146475751578fd21c928aac0f7025d454e3d286fd8f9e1bf28a8c147029600ba8a7c149028a00ba8a6c13f027a00ba8a5c0b301ad2e6e033823486b30d041ac460581ea0a4a2ffc60509ca17fa566cb9b05ea0b741788acc9737452c5cd82df15c1452e17182f9158927e64fc914b05f60b8c4fa514b93f22e6c1708a0493f30bd416e82f313f1452607a85cd0525451e0f98141031545160cd819f07a1450e8a190d307ce42e28a1c3e107b6430289ec19d033644f28a0c441086a4372730c3a50756398289fc203042944f607a802f09f20a5289dd13b227a00cc01b8e84a27b44ec6f0803d1b8944ee01a803b0082371a89cc1f106ad) (ReplayFast.packedGroup 6 0x1ea610191d48f3f0d948ec47878ad246e23bbc041230d1b4e10186d28ec71b0c3bb42138406084a130c34704c10966103825884bb081c12e425b840e096a1dec3690779131e0f6914a857b0d1415e422b840a08aa114c2050451089e102822684c70d1c13143b986d20ee215cc3450571085e101821686af0d041ab435586820d521a9c34106a50dee1b2837a88430dac210439786ce0e5a20ec36b0839107e1b5841e87e3131c1f847618ec61d82389c7630e251c063b18700837f1ea40df47578f521e1a37fc7a90dfd1c463d4871080231d5c00847238eae1c8a37bc7570ded1d163ab87448dc31e7c37046f58f3e1bd23c8c79f0f211f363e787cc8f0b1f3c3c247738f9e1dca397c7cf0e5d1d1e3f187468f2f1f8c3cb47718fc61dc23d8c7f10f611b963f886e48f2b1fc43ca47818fe21e023a8c7f10ea11d263f887488f8f1f1c3eb474f8f8e1d3a3bcc7dd0ef11bc63ee86f08f5b1fa43d646d18fd21b423c5c7e90f151a463fa86908f6b1fdc34847b38fe61a423d8c7ef0d21137e3d884de8f5f1ebc26f47ad8f5a137a38bc7b509bd1c563d984de837f1c5c0df46e58e2a06fa008c6e500211b8637080108dbb1b7400846d98db2004236ac6d500211b463688010a45f0fd41e9431d86860c7218fc343063d1136262844c88971314225444f898a113a1f9c4c707e50ede1b483b687770da41dd442386d6108a1c2c36d070904ae264812aa3df082c8f751e1899647828fcc37323f146ce29e91b2a2731b0c89c51db8ad2476a8dac5d7236948b628791a8832f0d0c0cb438386da0e0a915c51922b54866025917284d70d3c1354403899a100a245c4c909150dfe1b6837e87a70dc41e943cd86e20f321e5c37107951816106860485a70d3416942d7869a0b5a16cc34d05b110ae1b9842a86530d2c1944235841608d2118c20b046108de1058236851f08341474293841a0a4a219c373086510b61b9842c845f082c11743a186de0e82234c4cb08d1119e265846688cb132c23242d1869a0b4216ac34d05a90a5e1068296852308341484295841a0a521d1c36f07450e7e1b7839e87370dbc1cd439d86de0e721e7c371079d0f461b883d088630dcc218446189961182231c4cb08c5124e2648492891f1324247448d89921232248c4c9092145161b89144818f0dbc06351ff861648628f6c37323d913f627e91fea30b132c8c246e9841a1ba21c6c34d071915ee105857aa453012c8b152278f461c363f1870ca44b2e042558b8ca06340c48265223835e0772901c4ed0bf91cb63f1872c8f37050c90181848e9b1d343d4879a8e971f8c3a552018be21dac3ec4f2d9e5a4802910c7070fb1487e02f80c30465487629d85330ca9031e033853d0745030e06380c3005d486e2778023046548661a6861502820b52819d033087e10ec7b450339efe111c87b442f86e610ba818d033088e3cba796d2191e5a111c8185219887e10ec7945217888e10fc87c521583f2060a8f2d1e51fb210e478944cf8982133a1c2c0490709484e265846ca42314cc2ae520f8b22163c27f520d869a0504168520b8f461f863f187e0a41314cc2ac520780b6011c03f4ef787b20f9c77b52058d2a1a74341442f8bae10ba901c4cb173647bc30d8466a4033cd4824843d206d10be080842ea3ff13bc0118234a3fb07040e581828e6f1d5c39b51fb8392075c0c151f981ee10c28fbc01b004601fa8fad1eb23dd47ce00f807ea3e3132c23851ef80b608d28f6c4c9099610aa8f5c53b0a6e1ab2145c209051547a60f98182a3cf0dcc07b842ea3cb110c21a8f18a2f30dcc21746eb8f3e1baa8b4c1f90315239e43b883105fa239a886c04702ee021287ec36f0a620e7a77ac20b0a6608c239cc5ab0b8345e439c45298166098a15bc5290b820adc772c4df04561b9c3da459d93e22da22ccc59d0b3213fa5b4c207011e09724fcc9f921fa0ea487549f987560e9c88643d793f22da41eb8ee49dbf023c1f0916896d30f744fc4b5587ee0f4a4fccef507c63b7a4f8d1750dd90bbe4fc89f105de2d2c1808b5485df0b9c1778b6893e327e44f889e505d2279a8f1c69d0d26196a8f0c14308c945a61b4856922d2476a8efc03f23b147760e081cb0309476e103809504b94766286837aa32b0f9c286856706ca081c047803f04ba46541bd476b8f3e1daa8ebc1c10396062a8eac0ed00820aac21f918723020472383c79f0e0d474e18185f0a3a319240bc80890bfe0ce418c51cf8eda1c263ab8708a39b0f8c1f28ddca39713ac2768676973714f45cd51c98b120d1c0598260a38f1adc1ab51c58a1e159c103808f2352096c8e1d1750e31470639f8702a37f199c36286aca37b0dbc26684cb074546ee31d864d0d5946e604a825a8e7f1fa439f51b7a36e091411f8f98a36f408411d8fc4831b0634289850f220d06367ef850b1fc106260c481c3031946d6080843285770d1415d5139868244e28d9c2bf173546c63ac91af8fe21ce28d5c1fb2323050c0c546678cd2199c27f518b8ad61682119c20b04652e6e1058b9a8fd716242d547bf8ebe1e9e3d487a68eef0d1417291388e6705040fd83070315065e332819706391c96264834b0cea1ab21c1c04b07051ba62eb810105251b7e2e384ff0c22180236dc4df0dbe15f2369c509042d197638d85df8fd61ba2014c02921be)) (q (ReplayFast.packedGroup 6 0x1d3415e4d0d823a46043694d098082341608e9181042d335e28c81d5038e4cfa657c45123cd32062288c558a620e825a4c0f7025901f61a5834d069201f466b8b491a0a0a4437492e5265e17346898caf16962ac469087a9029e0bf49a24b4999ae01f434d834d0d520d245a48d2105422d2c5588c811a12091417f82fd048e315452a89e51a36195c0bb92b7169e32bc2238d0c99030d3403e834919ae2d2469082a115620c3c1888c810ca2345a68fc5f11a031f1c38f4c818d361aa468d86530492060462a4b4999ae4cc466b807d069a0d245588b490a2e346c12382491a12315418781811a2d2d261a6807d069e2c5c1a58b4919ae4d046408d1f1a0200f4916825704aa1c8438e86f5232e4d1c1ea83e706fe34329a3c34b069215f4054867903560cf29a2c30f1a114d0e99a8310a683335c2878d1e80fb01f468b533d8a360e1299bc5bf0be14cce2f887db0e46466203ec34d069201f418782db19ae4cdc9998651030211ac68d8c5504920ea455d860d02760af4227c74d089d01f699b933303aa1a6c0e386a90692342499c807d0caa4cf46868519267f456c95b804b03054cf61a493331a1201f499d84411a414cee55c82e516bd4ade28c838480fb342466b807d048e091468d8c55056b0d3c1a480e5056716dc13f407d9a120d341a5807d25ca341415a82b326660d2499c8d1706924ccc55993370c8a05dc2358d1b18aa2aec55f81f10d860ea495b844e80fb4ccc1a48d092672335c99b81d5038e32bc0c181870c8a346c1238ab9157e01f422192991a1901f61a48ab30d860d3c550806b00fa25c42639153262d4ce699c82e505d6279a99cc9cb05ce2aca99bd333069a0d2452a83111a120ba41768ab2a66b1a6c1a686a9069219543298179061d4cce66b9331a65e34141a6834905320a846848d210622192468b532f86960d3414892e50b9a32bc69082ab19ad4cb61a6834f2657016c11753298b1216a2993c13b0c1a0a0c16e82bb06824c963a48758a5df4a1489f442789da0e7c2138468a54b175495252a781724a9a3ccc143030906ee0dd80d68f2b07bc05a92ef099d1e1605a87990f2a1e143d083f30d124c5a991c1eb02b61c343d184cea643069c33a848ea63f02ec05e802ea63b2e041ab531b8c3a0b6298cc6c3262d4ae60f792b8a62f07bc26742bd8c1a04ec15e53158e961d4a989c4b316054c4625384a1185d4c3e2a48b0aa463152c918530d829a11a2985c1eb02bd03ee07f80fb03b944868908f0107b643fa984c54d07594c1e25784b1092e2a6a982c04901094c0e25784b109522a4a980c6bb251307ac94452ff894e0eea97ec1e90d6e0bcc1ab52fb869606740ee52dd82764b7297cc04b0259491e0f892468ac31734300455f8abe13842b052f783de4a0694080d6a5e34bc40d1828ea5eb014411552f380e6057a978c6e90522175424752ef87e24bb63c287a4a5d70b4430c8294a5d30a0c0cb52e785060c72972c0f5051d4b8e0a68466a5c3050c23352df86e60dc424652dd8c1a0aea949c01f024d1e0e9498782a5b71e0406b52d982f2022296bc0510a4e44f296ac6f70ed94b4e3708734a5a3011c02c802ea59f05e423852cd82ea011c02c807ea59701248b952c98e1a1d6c1ab52c78a720e82962c66b24a94b0e0a08186a58305dc04452bf89c613cc30052bd8a2e180295dc1e700e2035a95cc0b501a94ade3ca87a1099d1b763a086dca56b06640cd802ea567172c8f352b180e204e495851b98a9a01d48dc52b182be4a1c06b52af8a361802956c57d25571bdc3e2526d8d6e49b2954c6170d590ece1d992a78b1a0fc2952c5d10d594a8e2c68260a5431d7c3d384cea53f00fc054529d8da21c648cc529b8f4a1f3437e87a1235e02cc2c487eb0a52090c06b52998a36456a3dbc4cb0f6d4a5e3b987a4a52b0494091802e8f671ecc949c797089d4a4603980d6a51f19ac0cf9254a51b48e42d4528b83de01cc944c4cf244e057a943c70d0df54a16391876ca50701cc06c9281a2a6133a93fd1af0df149f60e98182a4f7453c16b527981720fca93bc675092549d61c592738c1a04ec227527182820b52921c587248549be05a83f3075216aa936c35917020352935d2250b5149a60e281d30309499e0a082d6a4cb14cc931c05b046549862998232a4bf0604043525d8d6e0d6292dc19f0921496603a80d6a4af14f41d05255877e1242929c50f24a348b4927c3810af949360de8156a4971f442d545ad834e19d424845a78b5a1a242d3524983c62e46360835894ab2e4419d8a54971b02d41ac80d717031bfc3af4a5594aa2e045c652478d860d62922c1410621490e05a83f0a4831bf406b523f8a2e157291ec7cd0b552e062568b80a477161c1c583f2a44b1d843e94b91a44a2e4291cd21f099d48de388875ea46b016404152338a9a48c62c385aaa43f1e9c3e851f58fee035a3c0c7810df1477e6f991d981ca021a8eac58d04c5471e29991eea373035c3fb85aaa35b074c0c55187a2a6035a8a5c7370e2d016602b805903b944f6370871496ab06f406b47f78e021f4a3fac0b501ad1fce08085d705291fc6009801f025d1fbe1b88b548f37082c3cd42b7840a0ada3f4c20b23e91f8e105921e826300ec09847dd8a1646b20b7c50b02dd1f5e106913c8f9f0f9c8ef4529868e14a21a0c341238d) (q (ReplayFast.packedGroup 6 0xafc14950778f16455c0188017002a004c1b586d1011e02448928293055e0ea483b83a10892108420f84d908f208ac1e89045057e4352892c0150026429c1e88479083e11241d090898752429279fc7210e0e0474037937115c90e3e27284e30a0200c400b836b1e7e03b41c79137200a44cc7838e81211248b49b79124a113080c0188017053e0a949f190b321ce0afc828823b00a242249b5913ea24b03b40188015245a1c84383811d029e11bc224841f08f20f4489283e116d90e3e2de838f22623ff410182ab27121dda1c7c0ed09c614042708031002e0054009838f200639fc78282ab27da16f40768031002a004c2108423089211e41d083d12226448c029809127d50e3e2de80ed09ca138c28084e106d64b4c8ac8ddb04060aac9f784210846112423c83a107a23bac779838f08da18842b293a109bd4fbe15593ed8f261c24391811d00ee085a9f5c2ab040616f4076836b0da2004438187d50f2604742f88421029e4faa969c0ed06d64fb470693ef05460aa47df8fcf05260a5415f831b1f423ebc10280510ace023c9698b68a7df4fb470685bd01da4fbc210878b0faa1f729f7d3ed0b7a03b41b5844907423f9c02993ef12020e3c9f8842308f20f447f880910aca44f29f8c7930f161c243ea811d0be2053c9f253ef81da0f847f883d108f211bc211814f0f261c2408e53ed8b7a03b410182ab0f521ddc0a787190e3e1e2c3e384210be24fae22493e58c4211ca79fcf8d1f1e3c746fa8e9727d60a8415393e51e9a3d7414a82bf06363cc479f823b2387159c89f91c316d14fae2de93e9a45a1c7c3e393e78cf617ca9f2c2a105263d329f1c29f052642ca9f0d36f0eed4c3630f930ca7bf138c27083f5073e4f7600e83cea7b701148cc5167812215941f0916707714f6601e80371ba14f5e03e834d069208f411d830f062205d43238c6e84ab321c12a82991916345c64e4c858a2a011489f42558a2a011403e8c8504aa32642e58c9d1a2e32bc6458c93056208e42958055042e08ac9eac7270e35095621a80ef04a92c7658e8c8ea7a7144c2df821716af0a2c39f8718963b31f49de8c8718f23214075829f0886095603e834b069a0d3c5a78b5704aa2c729bec6470621095612a8515008a0d94102821d044a4df29e8c0ef27a14f2629893c8a7a31714211430585620c129e7c6490bfd1f9e3b087e68f831f1c3e053cd8d7a18ac3f3876106ad4f2e35e8356a7930fd41cd51c181d6010c08e91c1051549b60f6926ca77b4ef463e53c787ea103a9e2c3f508214ef614093bd0a2a144c9cb53c389da13942ae53c186f646742bc53bd991e4e6c63c807d008a4d1c1028c99277e329c15593bd0eed4efe1a5834d265d4ef62de843f01da4ed638c87210e3e1e2c38387c70846462425385f2a76701440aa8078a7370d2c1a692e4a71f09ec2ad4d5f8876357a9c6c43b0be14e1600b801f26b14db61a7834904fd4da62b3816e8e7311ec1dd4381870215e203ec07d0e720d341a793b29ae3004c270915a8e7301f49b6938f0e7201f49b48d70a6db4e3439cc07d265a4e146dd938527764ed4650850f18de00dc9b683d500fa34e439c922d2736353c9de829f19994ef69c293b518de00dc287936d07aa4eec39c913f069a09146b38349061e05e46d74739811e1c64390871d22ea1bd48cb825b014a15e42be85890d661ce429453bb8ace34e29dbd3b70f854ee605492ab22dd4ede37a9390a76b01f49c28cf726d233a499683a918a1318e6318d71875235c29d9c23109c208bc009915aa7631cd437a8d1ea71b4e3403e53af80824dfc62653ad8b9645e29b6c07d26ca4db29d5c6450aad4ea607580ed19be4d1c67753a7811e34aa9c5c5692296476a633c3a50756319a6becd7d0a12141c6724d7d9afa145467b536da6da4e2c03e53a581de1b429d1c04702ee02025d5c2e517554e863e385f0a6734ce455843138c420bbc1898d56a73f13cc2fe536b811e4daa9cec013003e04b29a1c34d06924d0a9c6c3ab27194e6e1a5834d069e4e66148828f09da007c11b539786960d346c1932f1a854e2e9b4938b1afa363c99683a718dd4e5609793938676180a9c8c08f01494e2e9c5938d271f4cb4631538da6d20e949968c66a7174da41d483ab1ae14db603e834d069e4db42708230a71334043ee53878ace1eb29c2d36500f94e0e0098386a70315a41dc537f806e00d4655537d8da21c6410b537b89d60f3a9b6d36d00f94de628982a1042d197632e913e9a1b03ac14f8d0ca6ef0fbc9bac0cf0b4610429b9c5131b7d4dc638c87210da21c1c04e811ea6df1e44390536d869a0d3c1c38013045d4dae3708720a6d30d341a7853d00ce08da9b3cd631b6e18946d75365869a0d3c77a536380820a940aa8d0ca6c3143c8cc838122dd4d7e3108476a6bb02449adc7210dea02a29acc0e501014d5e228935580ba0e829a9c0950ad20eea9a8c09101514d3e228846ea69b0d9c29287ac8bdb1c7c3e385eca697145c32285fb09da15729a4c51906fd4d1e1a5834d268b04042eb8296a68301241c3533f809648aa998cd1b0149474e1a7834905651d0e2df80eb26620a2c3a1873f0e0e1f548e9811ca6630bac1769221823a48842f8532f8b9a0a42690d2ab0151347e04780a89a371bc438e4d17869a0d240bc86490625344e68f82168e9b) (ReplayFast.packedGroup 6 0x38c2373c049013a38441018393083a0f54018801306d63a0c28787910dda1bd48ba8721227e38c42b3808f04b61eb412f82210a3e1b9a3c8c1ad1a3e38c2239d183245902761c98049006202747078513055610fc2de80ed00221c64390871f0f161c1c3e38421023a17c4224814f0c4211cc73d409d872616f43c882ab01391e462858393083a0f54024803107d6381c0488565035a19ec23d83bb087e16f4076877f0ef61c243e3878f023217ac210814f0c4211242398e0a8727012c0248df9083a10dc6fb8049009637842de851304060f54009836b07d637bc04885650cf605bc23d86db0f7a147c1c9441d80120dfa1c9c36b22ee1e2c3d683bd083a0fbc1c98449074637b23bbc4170eed1e36335848a8eef122c23d83df17f51c9e27682348023080c3bb40098092012c1ba851b06fa146400880088dcf08cc7114011802a00c421c8010871f15941f083b9071e1512369c3ef0771151604883e10149004600884371f1d004600884371bf10e460bf816d03b90046271850100220e4421b8544883f11dc309846e87230e4421b8f9087230e4421b8f2087230f842b28091049244fc38c87210e3a45dc37a9197077202941c7d3770af1004621b8e9a8013138c28084e10062005c00a801306d60e3c004801107223a647428e9b040616f420f87190f161b9c74885650f5a149474783a108921b4a373c3d108f210741d4844907423a3a20fc2490a0244fa1c8c4e30a02138420f8f911e3e0e441d48f74872309242de839f07420fbc224913f0dce1c647bd878b07220f42373c091049244fc38c917707be11ec1db441f89c2107c79085bd07523c541cf83a127be0fbc2248f1707721dec3c786d388f610722a2cf7d079e0fd41d48f76883f09241f48ae4877302442b29124872311e420e40118a020dac6fb8de11bf237142de93e90406139428082a1054e379c6f48293052a0afc18d8de31bca149c2b3914b00dd002627284e30a0213840188017002a004c07680090b7a00441dc8e0f1b8e0e443c9878b0e6e1f5420f82a31bfe0a5418d806f1bf9107e70785bd0fb90e461b584210846112423c83a107a238147038525012215941f08901072244f21dcc5bd01da0ee420f842308f20f4423d8dd4883f080c9f043b9855616f41dc87930f161c8c3ea86d30a9e17c21dcc3b90b7a03b42108423089211e41d083d11cca39bc0488e7b07224faa1dcc2ab0b7a02769c4922c8023139428084e10a8a004404e82ab0492085c20f8720813b16f4076850109c202741dc82a30dce107e383841e8773138c27087910f1a1de41dc83e11f720f3c1fa8726877313841d48fb7073e4f7c1f78fb9012215941dc4791884211241d0872787523eda373c7d90b7a1f7404ec5bd1f820a8c04e87d90be2188477687930e12107e0d69188813b16f407687070f2204742108fff029e107a008c50109c21c9c008824b048602747e88ea71f4502762de80ed09ca138c28084e10dce027414a46e789ca0a4a04ec24304960ea41b5809d0e6a1e442108423089211e41d083d11161027618d806f013a0afc7d4401189c2140439385bd01da1394271836b00220aa414982950dce1e4c2108423089211e41d083d1075222c618d8fc71fd23f8c15f83e11f363eac480852727151b9e18d82af0e6e1b9c38b809d057e3f440378fa8813b0c6c7d18f9300df159c5b4401181da0dac03787d90fb61c1c008406f89c2140439385bd01da0dac2f886211dda1e4c3848011a31204740378b6d116202740084eed8b7a03b42108449074211b474f4ee587523fa274fc3a91fc91c9e076836b04060aac1248f3e8e070ea488745458b7a03b41b585450e061c9c12493b5042d1c9e74f87270496090c7518e9d1d4f0afc11a4e9f8b7a03b43c98ea708411c9e1b585bd0e0603b438486e7023a05547518293055e0afc74e87178a4e4bd2381c2ab05520a4c7588ea3055e0afc74e8e9f040a149c12180510ace3b922a2c54505460aac75045458b7a03b41b587030486092474e8ea11d6208d410482af05163a7c39f87450ace1f5438b85450be11c0e2de80ed0e4e047438187050f161c7c21086d31d4f11241d08d0d87523a9a393c5bd0e4e3c047569389042d1c9e0a785bd01da3fd43c587d526be17c2004c0ed09ca14042708031002e004c0048eb31bbe09243938ecb0b8a0a7c10b87190f16108422483a107523bb2393c0ed1d6609249b18edb04920a4c15782bf1d7e149c36ac05104564f5489f400981da13942808031002e0dac00490071d06080c124936321d2343485a8293055e0afc829908b0a4e0144047822b0e4e1b5279fcf3f042d343612480ed0062171414f8d0d042e053c38c91350f163fd6210841f889211ba004c0ed09ca140401880170012384420f922d0e421c1c0d6811e883f0a7c720841f052a388c18d823d238638c220fc2a505260afc728400989ca138c28084e1002e004c004841f07c23fd49ef83a91fd53b7e0a7846e883f03b41d48feb073e0e841fa83ef08923fd4048856507721dec3c784210b8a3f0c1f7829506363ec476f83f51fe900260768031002e0054009836b0406092489f93630e3245dc3c58f3f053e41dc004805100a640f41cf83a107de1124210841f09b611e41e89159224b0f841dc503da19a4294892903ca2b343548539045224b)))) (q (q (ReplayFast.packedGroup 6 0x1eb465885c5196933061f48567007a142426486ed0f7a340c68f4cb186d6481c2b3808f007a142410184c9099a45d43d6806f04b616ec18d825f052a03a4012801f0da20f4c27591bd198201541198cb0989f0e0c0068c7126e20e4c1f58cbc8727313c1d28cc08707316c2b3800d007a31c428484c9099a0e4c9b883cd0796005400e802509d6138c8de83831a6644fc10a8247047a34a48cf4d338ace1334390871d0dea465c9c893750af10e0e1f38383007a14241018d731b6235e41b38d330e3244fc10a8247047a4e2a699c56722ea1eb403785c50b7a0c6c6a2936f1b0934a604787bd0f8645d437a825b1a3e097c0d58233024e315c0ba8d0a87270f5462d8567007a31c428483931a3e1bdc37a87c50e4246821c9c00d18b60f542b3803d18e2142426683eb072615e42d18d290e421bd47dc93909a5300f4284854d227d0e4e2b3808f007a142410187bd0f861f148ba86f50e4601bc12d9391227e08540c980b303c2091c11e938b01ae0d9437c83a50a8e1d447cd923d1b160e4c3d64d038afa129c25984b9184532ce1ad827e98b700346598d3d18e20fa42848203099213346819371079a0f2c699801d0ac613ac27184f306d646f4697852518b61c6438e87ad232e16f42be8d3f0cf2180a681cc7107d600f42848d2d18b61c843b59183086a3e6c6994c5b807a142489f82471a5200f4284913f042a08f462d8fab1a054fae07a8126a5ab0dec96a80a8a7cb45dc1dc538b98ca35647d58d0ea5df0eac63842298a4e01441218228842b142410a520b8a1244fa6dec047234933662938525198b33640638cea8e6f060423a400d98e21cdc6de8cc5001a32f49058cc1189f4f6c1d58c4ea4170e9465e52078996133429385251962031c6604cd5a40e309a006ccd5001a31c2903cc2d09362a42006c50527da331c2de8437240e3304292800ca40f132c266839b0a3e0036006856519a547c600b915a9b7b1cdc6de8f9b0eee36e435086990992369421b847b0d064fbc6da51a982f247c26dec7771b39106e0bb91d8872b106c1ca86d098c30eac630477b816a4bda38ac4cb27c9003623d83690e721dec3be878f0e2a00342114db18996133429385251a1e031c6b94d8d8996133468c80c71b1936a607292069b2f132c2668d23018e365a65cc0e508251dde34c86a727164b4a39bcc710e6e4f8c65c86a107da36a43bb8f751b4a367c1d58c6a8eef10d43bb4da987be3dd435084c91af211ec3bb8c05095612b4603833b14fd367e265817708dd366e0c091f099733dd46cd8d75086a0f9426483ed17f62ff424c849b18020cec53d47379eea07240e88cc503661cdc6634cad8a360e149f592d28e6f334c28185650e721dfc8bb87370e461ef48b78679196632b4037803d227e0c6c1238cb9067935fe28491a899730d6c65c4d5188f64f4269dc0f5052933e668f92d50f3d333e56c82e7159131c6638814f25dd328e905862e98e333e46d88d7f194636a421a8c711b3e11ec6de83d90aca01143cf876522ee0eec04a8d3a994736f46388d9f1b6235fc1ec84cb09920dcc8da8d511f36333c021844301d61e7c3b68709023206b465153f180ba46f28bfd17f0775370638481189b634fb46d48db11b8236f46388d9f0d421a642648683086e11ec9f7c67b18514fb626584c9085a47b400b84e522b536c628d92ef1b620e149f193eba3f64fa63249212a7c7146c9f0c04b22b54f6e26584cd1bcd4f065b88a4b09362dba9dac1c903a2132408281ad036611ec21c8a8aa7430f6c1bd538b82f24e2632a9212a6ef13b4149528586f64a149ed53718996132426683cd07960094279843298e3132c2648c711b5213349b883d3004a10b29b8cc711b5213cc8f64c7198e2328a9afc4c9152630a424d8c2e9ad30c6c19e4c7199f236f41f4803d25de4d7c6678dbd0a1e34ec047856726e206ac05486f70dea1f14390857d02de44fc33c8dc10bfe31c43248db098e31a643538d690cb609140bb8c70a6e34d7c6678dbd0a1e34ec2b393770dda1bdc37a91750f8a1c84037857d245a0c6c9b85377807a4d7c6678dbd099a4e4406793771afe0fac207537786d610d42b3850f0f9e46543b6876706361c8c8cb922d0afa4dc633c833d06b635a415382991b8235449b7c0f526d7173414a535f9b7a06b481e8d7f25470fac951503d807603b41b5843d207a1f3a977cdb125a7132c23752a3899213341e683cb002a138c1c349ff893227fa92bc4c922953bb626584c91dd948f626584c9099a0e6c1ce84eb239f00741e951c3808a4bbc1bd518387ca0dea8acc0f50259452e5088a130936270a89ec0f5065e0a52892c0b92545422e16b8290a0ef132c26484990956306a61bc4cb0992308424a8c36a07b473c08c4ff59fc60d5a378d21f0b551b6637886d89fd31b041aa4fe3a47a1d727dcc0cf08253eae02d804702ea4d627cdc4cb09923cfa7bac5cb23d93cfe07b842c9e2f19242384eed86e646d2747c2ab042d325664a80c71905379e02e839c96d32a4c480c499151522c62b287d98a1a4f023eac06724ad1e4e364865a8cb31b1c32c479181f645e239cc09107be1ce2373c6e705420a8c6f046e79bce0aac6ff45c389b6108a1c9c5c30b8a0c7204ec049013a0e4c20e83d50062005c37385bb0b8a390474187910dda45d414a831b00de) (ReplayFast.packedGroup 6 0x1c562a0800d276a0fac6ce45c38996132453e8a95092e2a5a290c11d19a60e0a227c49b13490c561838186823b148438a8c910a421c541c183670b86339c284844f023a34b40208f751af244fc38c80ed0406132c04786d100a6319418a8edf1a09113e2a08c7b1b3e113a38ac7150a3615049f08c7a8e2b0414656466196d22a322e1c5210cc21c540828cad0cc2339c6ac82490c92170c63247158a82003463d8ce119191986123824b19ce4cf462945c3830245c22b4c2a5042d12fe2a084bf001a320a25fc383097e0e946874547a6762d3a291c47b0b861ce225fc1051a3232b468c83830d32132c353854125a611b432a81810752315a18ac6990d4e150415582a5053e0c546c28d231ade355415f84bf0ca613461ad8310862b0a7c15284d1267a343c6ac8d45057e19240c0831489a34cf46bd411d8706112c2688523023a0a942218d59089e151c6bd411d88960e0c08e83a5089d04761c183a50a4613440208509089635ec2a38d59048e085c08e86212425047638d86d70a12047426685510b4632e22a3c4cb0c921cda291c4d10a12080c225838306ce047426584c9099a14846878d85055610fc6bc8373236a10b48f68d4501d2009427685bb09e60f4c6ba83a918ca47bc157828b0e82137c2b48d2c8a430e941c144d188961344673844719fd13f600f872689a3134422583831eea0e946bc44d1889610f4673444f87523192225c44b09ca47b428d84d088970414225844f195a134622284391b59113e26584c923e210b2225c44b1eea11146dc444b887236921c1c3830843132c2668cc487071504694838318d200dc1248421089610e468a444b8a8e132c2648373236a3dd421691ed0a46365c00f84ed05424f4c8de82af1a2208dc64a825f1b26471469744218a8e36341c18c69006e09242848661042e1c6438f873f0f161f1c9b18d050eee340c0a7815109a2148c2108d15089e112c9e98f751b2d113e2658af888971d3422544218b8a0a2c21082bd0c1a113a268c2bf09fa14846cb84d10e2a17c22a3c0ed01d6151c68a85d70a451dde688836f070631a412480370a12085c38f87c709964d8c6828d03029e11d431086491b2e13442f846619b1a0aac1528d9727d2340a311c2bf06210e0e07293db1a22016c1c184ed09d6132c26484cd0a82104c20785a307aa020c6c98015002e00c4023804907a610cc63d8d731b0e345421e88b08a8f132c26480e901da10cc68a44d1899613242de85bf1a2a46d42914383a7e233ac9f88d110a820e0c2a38d2887074fc41c186611ae50e0e26885230c46340c12385091dda34541b593f10a82011410b87210ed632541c1843d0f9e364a330c4d10a46188c6c685412329149621f85f089a34fc4688805b03ae1a9c14084d105aa08d2268d3f11a2247bc9318ceb1a7a142414f825f1a2234bc64a8041011e466438c91750e7e096c26d8d12823b150428f85270a4a134463493f1023a34a2311d3f1240d0476293852509a231a408e851f1a2233642a3c29f054a148c8d48d028a870afc149801f1d4d148e26584cd1a0d134629285271b1a13441d58db089a30474292852709a2340c69f82a519b113462a084d10a3e342c08e85250a4e148c6cb86490a3618042e68d47053e3362291c11d05563362290c4cb1e2d047629285270a3e15046998d8d0a8636c46858d11097e31a408e84d198f633843bb44bf8302337208ec5250a4e151c6cb851f1a1634446998c470a46148426884d9099612fc264803519b2312438c87210e3e1cfc3c587070f8e344c08e8d151b3610b208ec0ed087e108408e84230be217cc09c86230cc21eca624c249042d151e29285431b6204142938cad1b19150e29285270a8e150c223843d2342365a2a1c5250a4e363469985431b2e19246244d9b803e08d2689c2af057e351c075828a989314942938d8d1a660eac6cd8c688a87151c021854319b1311e26584cd1892031c62345478a4a149c6c68d330a8231ec66c8f9b19c2011468a8d970876150e26884d90a86151c6894d019a02085a903cd112353016c75351a19eea34528cfc041023915de8cb85769a0f351c0638d069a6734cc29285271b1934ce6998d3f020a47ec9694d158996133468a80c71b1534fe29385251a7b15046944d33a5a634cc776852527b6362c6cf92071a7e34f407684d1029e0474382871f0a8e085c66c51958d321a9c99e93889a7f1494293843d087e36c499e8d969a7b010466c4d339a664b4c0eb86a705aa1494293851f23f64f6c8f78d109a67149c2928541020a34a60068c949a17132c266839a98d3132c2668c69018e315a681c4cb099a35740638d0a992b132c2668c9499e308f41248c5699b3132c2668cd899c319248d44cdd80b64c1263dc00d18f5334e1d28d7a9983081c2819386989f0bcc1c9d2c902b500366388c4f001a0e4c9518cbc989f313c1c1800d18e2337466092a319cd33061f48567011e140c1b2803f18b633fc7cd8cf1086a1f3c8ca87650eda1d9c18d878b0dee465c9b780a90afa338425393d09963129c63ac4b3184517ae33d85ea98b70d942209369233a1f3a627cc71189e00321c1c00d18e20e0c627cc4f19a5049e0128126989f48f46c983a918ea367c6da438398b600346388383189e32c265ac27b081d32c6663836b240e159c28482031982)) (q (ReplayFast.packedGroup 6 0x7a40f189c4a8cf0e9c77050f38396074c04d914c879715ac1fb83ca99b333640dcc1b906390f5e1eb83df07d20f9487954658fce18aaa31c7f326194fc602a822a8d1f1a3c9f85461816a02cc599545f8976129425b8c28a8bb5044218545b83d2077c4af5459893229baa2bc1f1099d328e35d8609194518b63f085e30c5951560808430a8a739441d390c2a827179ca094399873201a2a28c3a72221513e77483a91dfd513624581a8a8970e945b44e959e3600f474a4687807a1a1aa24d0c721be0e9485e5447a1ca3b5c1f390bea88b1b041ab4db19b620eb2a21c3db1ed93f0678f82a31f8151062e68292a87f1aec35e8beca87b126c5f44f4f85423d3aa1dc6bd234140e60298051207126fe0f881e503d626fa99dd33b1ff950e688082a1213150de2508be4a86b14d41cd542f89c250baa19ca7709362faaa18ca0103be29c21c9c139072550be27185a0a85b12ec2538c04a85703f4190828ea85301841cf542785064b72a12c4b115c9508e4e2811313d950861d58dd8a83f12bc24c8b6ea83b3554316541b821e2ae2a0cc21d057950561c59415099d505e296855aa82b4bb493c54138fc218b2a08c4ed09e61682a07c2f314a9503616a82d3029208caa05c20b041a0b4aa04c52d0aad1cde2cd8736a44f489c0ac519ba1c2466c85e439383d204341c9446188ca11840a5839e81570ba40555407a30a0c3aa02c377217d500e0a0830b22d13ef61518fbca803019416c53ff9fce0e9c7ee46878a1e44fa318c5cb0c0118b631886870c594ff61788340a7f7067c0d953f983ca257a9fbc5e70bc62c0a9fac3e91dc14f4623393d108c14fce0888a2a8f0702e409d87828bc3178c2f08ab89b370c046cd4783871618343c153f18e960aea9f7ca7d20691b6636c80a8a7db1aec26753d9804a007c06653d3829a0b628d4ca9516d20ea4373444d82761132529d3d32352294a9e9c10d021e2dfa8d4c111151d3a261508e889caf07ac0f3897c952b2a5472b93d320091b9e37391a8a7a70a8c1558fbe8f071e0c1f953d1828e10c27b8cf691ee20e947c353b5826e4a229d9c4910916068c8bc4feb8d7e133a72bca951e392da65b48fea93f327e472b4fd587560ea47ea53a1808a0dea9c5c6c325114e2607e81dca2871afc9444ed1a2863b6476683d91da14e1e73f8e6d07c2376a1cac4e909ce0e52762c1a7034210c2760c14d05ad372e6e58ec107523b129bac045042d443e87f83a5221d444e73f9103074e444a002c7bd0f8a45d43918005227d4dc68918f0507b6440a9b1cf2505423cd299dcf87053e42aa87ec0fd21f94cb607d8430a62300f49719390a60b00f405392e39a3644fa83bc65120ed4b4e73d90ff074e443a964c6510abd463608681568dcf1b9c6fc829f1c8106d68c683ba82c3010489f415d82c206d40ae529785564a5a950c6210abd4a5e2238714a50b018c11a52839f8a38041d58fcea4df419471283ab20b949768728e4f0756430291ec30d010d481e1518f0c9fd73fac78a82a31f6d47b63f982d89fe73f7c75883db1fe546f635d8ca2a36b069c19451b180ce08ca8d4c6e71c2146861ab87e70c5d39865b38d9f1715395e73c8e611cad46567338e81074a39728c1c06508b20e8287ec321052943b67b584411f1d18ae35885e30c5541de324851ca0771aec7ebc1eb099d36d67e28db51c013f1e7858f1785463e52776ce11074e3faa76fce0b1fb60e9c7f24db5874e3f1a6d8d297099d366e0f48d9a9b3f07c46cd4d9d87520eac8764d9b8d86365e95091388c4b189489a4d8d81f610ca651cca3099d361632484768157182c31740a7815600040534d7580ba43f26aac7e10f95351e6a38fd707c23a926a3c3e707b23aa269fd107224e0f6c7844d3d81f20a4a69bc05d073d34ce08f8d2d801602a2694c0eb0705197601b865c88e700f423947919eea1e423a1c2a90e85348e0f392828fdf15ac3f74c4783da311a12ad3bd04a917ae28585ea9a3b08fc9d94d1985424f4a3f4d32d0fd122c607e88b08e2b145438a4c498a12312268ac03d227d15a602085689a2700fc9d0465986961962633c03f230530de83b8c3698c7319c6314d1189364c421d9c0b90765085601b82148e2f090c38b4d0f808a4f62685c1e324b91f3e1b287ce8f0f081c3c344bf897e3472683c51508861c52682c08f0ace096a67fc0f3025d33ae30f92e299bb14b429786ac860b08e414c830499b3182c15d4cd3833e123a662c2a505523842648c0650739320e0e581c30365109e00f8147084d31ee2b583d298d314d41cf4c5780c20772623c353236214a25b4cb6905420a7c7bb4b699e8e0aac8524a95952a42cc1558f4c952b0a8414f8f8e94fb0eac1d3903a94f301f411e82391acd197611d865d00f1095612a8c8e916307440e78835a54a0a52419c4cd018207720adc1e902b51ece419883509fd1dde3bb87b316be04344fe47b38226043c4f34777937e29240888a6a8e9b0a0c15647418b0e02d43af875d0dfe1d5c3e6926f01ad1cde2cb84fe8e4f02d42c383f28e2b011494245c38d2e1a7c34145218d8a194a1cad14d03050e0e2df828a823b0e0c1b381c903a213242668541023a14847ba8c9f1b4a003401d8105036606b438a85c30e4e36741e68d37011636d410383e9015229fc53c83950dd91c9e23d83df14fd) (q (ReplayFast.packedGroup 6 0x33662de84228fbf1f7c7a8843b1e911f7e223843d215118ae17182830c16198c66c87df0c5533663a4875119b15526a8a87bf288937366e68ddf0542371a3f6c531073506960d295488cfb1fb433e5553821a2df2aa8c27906791fb63f6876106b1553e2989354aa9b146c1bf45fb8a2e17eaaa5c30d04fd55260d1802eaa8f164ca0b5277834e49da339c66f0ce613faaa2c7230d0d550e1378ba2aa831b243098652aa7f0124a78553d8ace493a624c2ab189154ee00f9178aa73091c2b4479da2ee1e720cac0f7005d024e8ba809304ba065436851698b8a0a2a03dc07b22d154de2b283baaa6b455c97a553388d6542a935c0b924d554c62fb85f90e6d54ae1a686150d5954a636093d0aa4b019ca95506f8c261952834d52505560a847a24e27a0d241bc1d48e26a7ff3b8477483a51dfd3f56a948fd527fd54be0c08179235154b64b88073139554ae29e839eaa53383470183a51c09252e03b80751295549e30d8466aa4b3c4c1518fb4aa4704bc0c25521a54a0a42999c5132665173e2e985cf0d59185e30b86ad0ba611a27ecc4371fb1547e2998234a4b317242e386aca3ab07b492c4d65817247526b1cd651ac607726cbc6c103e2365aa8ec6110c1e13faa8dc357037a1d6c38692f2a63b07b498e55198616499aa8bc54522fa0ee298ed31d01ad48e691c87eaa5e7079c9795237a46e5112a8ac6bf262d544e3628682aa23061c02394f08c4f1ae498b87a30f4a1f843e68627240f1a342d54ea19d0a0a8c7504fa7a40e3e9aa87c50f255936be03e8cf3047a36baa86d09121c60a847e6445d88ba01941d0550b8c26119aa84c429092533e61f38cf8a7a3162405991b888c31384272846127a210c400f839eaa0f0e6ca1a95018a721ab29fbd3f72a0154168ee81b2a8a34404a288e7ca8a7514c8665503824a048c1a780c303ba066c94a550194aa2c042f48b14a9ff152456054fd841609aaa7dc0190042020aa0ec549283a51e2a7cc061073953de0f68358a9eb1a1c68d8d1e8e8307b4360874106b151e635c9478a4d71634953926b04c546060a08182822f460408b50f9887243e2a66d4cd220953ce2c392249aab35542d554f180ba020a15dcb010a922bfa0dcc75b0eb21d2c3a881b9057525ee335897b066e265aa3dc6b928f547b60a68ceb230a2e8c8f6497b8cd625eca7882f1131553c63358d9f1359154e2aa85530ccd53be0a08318a4d71d5c39e411d823a31c2684c6c124d60d52090c515087a03b4684411b8242000c08d54ed8a62156a888d13307524442a75c52d275553a635f86b517e9539e256849514dd539658394e3961e129c51754b3895a52caa4fc54d0b4d347601a8d1ca8b71454a4f543f83ce516a93cc6b9287d496e2c69278884f185c2134c49806e31228d8c66b24b53b0630f8ec0974714f48d84ac7958e2e8ca718bc697470b9417f8ba2a9c70bb45c954e1829a11baa40d4811fd5537e86f8fcd047a4092634c3fb18d13fc67f8824704823e7a7f8cffd0472412a506cff129be28345e354df85fe0c0c4fd522783d6489aa6ed02b047a3f4a506c2fd1419536e29685190ab55366129872d0eb529ae5eb8a6b09362f52a6bc15f29ab48dc1a954d380b6526aa68c4a50962308aa67c099090a06a2a66d12d087a3e3aa4bd4cd292e3c82a66c43b088e3c62a65c1ad023e002c05154c99e263ca411e8f6a9d733ae4752823d1dc5287617f8a1ca97f0ba45644bb3a97e0b9417f8bb2a98f14dc1184dc99bb609046e44ac795de2b541748ac69c4338847e894c71c1d3886a6494c704723882a64ce4f047640a2a63c245047e3e8aa62ce791c3a08f470554aba956413c801823b1cfd52aea558e0f047a3882a55c249295548969128b90a987373c1d58ecca98348941a954bf97de0bb45cc54bd95ba2b2c1748b0ca97707c40f28a24a97301dc0af4dd39ba60e946ed538187560e9c88a4c318a9e15346185225a44a16a204ac095270152de22084351ced52d6757823b1d7952ce24a8a2ca963091411d902aa95f372411e8ddaa95b3abc1218e9ca9233cb411d94909fe32744577830115a93e767f882431f3952ae7d18243200552a67a98f6108763d62a53c509226d5296a518e151c1a37ec1208e009c2b385412382391c3d385670a8e4ca947528c125823f048a3e82a51d4a11f2e090c7e754a1849208ec813549f8a1a141c801549d8a12143c28a9102a93714dc1194e15847a385286ed49b088e10f486e549ba18610fc85d4e398b7a16fc71c54999a5240426f8d4991bd637c421d8df8a9335264223843d1ced526672e843f1ca9525e21e8ffaa92b16fc2f94e139c5e08f470954938b7a17caa48cf2d0486401490b8f1ca91f3f64789843f1fc11976028865ca91b392c7e6823b2049522e23b846d028611a2607c54f0a9a303aa44d489048609247c954899f5e08ec807518b8a1e140c7fe44018802462aa2ac5d728a9521e0208deaa90b07e4a1854838a2a4c42956c567011e4ab405254698a1a06324dfd469137d520635f86f09fc71b047f19248a8ff126c5fd5431830606240a1846c937f26fca18547d81f610b2a3dcfeb0a921bc2a3cc5490b5551de0f881e9106d51d628493108b531b042d45473874e3baa946c6bf251951c60f8946f8d86133ca36c7bf248d169636085a528d748945c85469937e) (ReplayFast.packedGroup 6 0x2134ad184f9005a008c277836f295208dc14994a5235221aaaebc58928f550562c69414abab09f442655a786de0dcc304860b2b4d574e13b884caba30dbc1b9887f261a21baa0cc2df2831573e0e58186ab9b030420155cb8d6e4c72ae4c92f24ee237aae3c6c10b5557162c38589121e49d444c55c3a43634d244ad275112924462c48910ab830d6c42655bf84ea020a9c6c1d10d594dd628a93748e8b14442df80ef0e8a1f6c9c642d38c2a0b4aadec0e523ed4a76101803d01224a728e1c5152385448613a921a91df56cc07288ef2b6543c613c884c9de3448477890f107c23b82addd0910542438a778c3d91de156e601b850f070244fa778c3e71de156de43f838b10ed56d62b283d90af156ce273836d09de0dbc8b089f8ab631a743498656a8db1f4c3b08fe8a7e351b4a2b50338a564fc221ed03322023e2c21e9128ab5f161ca3d55ad84f61032ad5c54d0b55107e237841f08d1568e13795a2ab530db41b883eca96b09940ee54ada95a0924a5a55a7919a4c3449355a3909a09ccad155a58f9a51e2ad1d27508252006256849510024b7c40d4943ab4624f435f8942ab471ae435d893891ff161c94648f7897212cc48e48eb90a612ac42d484d91d623fc42688f691d723ac47b48ef8046006c04148ebab4223bc24a88eaab430dc41b9878ca4eb167cad0484d893212cc47792df10991e161c5878524e956861b783710196100aacfc36f06e2164c20147bf8d864c643df94f6a5bf067c96f559da57249fc892514981964522acdc8c7261a2452accd36b0fe603f409555938c2a0b4c90e940c8ba7174c21552c386164b0aa72d59315d53fce0f992fa9a8f351c7f953fb83e64feaa59d4b329c9120e3568483274d565e7ae90bf087a4362acac2f51b3d564e51384b315e1564629c861f26a9563e6dd83e7194156368b983d6ab17125c25884a915155626362846f0cb5561e04c83d2ab0b14e43099354a4a30fac9285069895e12a45814cbba0d232eaac1c2f305c22b12ac0c4b312b10bee17d8ab2aaff172c301557d9f163c6c1508f4a938f294c4e3811313dd2a3e5478c2b096630caabdc6c50cb54e7e271939eaadf4f4c08091849fef3f6c7fb843d1e35051e0a3956eaaf3172c218549d8d4a1a5c32d545ba93a516c7ef85031fb955de2fb85f909fd189631291309aef1b2c6bb557583e6540c0c3557389d60f4aab8c61505b155be309846493fb024405249c3938627f2ab6c7f3071955ae20e9172aad3050c309846b08c94bb69769514aacf14cc94255658052156486f5519aa321482ab1c2ed16954c269848feaaa3354c42fc91bea6131e8c3b89308a473153435f9238a43f487c3f553ed83de4fb2942c14125094f4e30f93d2997732ec7f053b1a76201baa54c1fb23014c5614192e9262a4b72a31c3f519214f7e31a846c9c6b0ea471a53d787ea54929dec0e508294e9e2e78430879b025c1fc83cca6fb13b42728556a5b716dc2af5251a7be0fd41c38013002a4dec1cf4db787ea0e7a6d9c01722e536be28d86029a970f549654d358c2a5462679d4630719332627184f30c05327664e8db31a6a023c6798cc9007a352c39086f507d202a26a5ccf31b6601f40ea81d9038e073c1a6834925b61a1c6db82391b5e4df46b14cc99b663274679850f0d460d241a581ab067a1a6c34193a70cf207540ec81c7039e0d341f481ad24a215f466487c525ca1c8c6a5868705324f5c6b152dba5b648b29d3c5671a694b6e1a5834d25b54e26067827ea65b110463352db85560a8466492e51a954aa626592a8a44316f40769220a447099411941b781e604b409781672445065621a851518cd0366023819481a7034c0db80d8a40f1ae43ad875d0fc21f34903862e942f07b405a92db0e4d270e99689d5271209dc4a883351386078419b8a17272f1acc9e8538984da277a996c279142945a627084ed0c05360e06585cf2659360617f91389aef0c2430a865a8de3162435f86f12a29355e86e94a88bc317845614d43a8aa4c32695c54b04a503be07791689a3303bc68c4ce58d4a534c16b425584aa31f265dd069213e0a7c7b74c8f8a2a142485f4c0f8a1a141c288913695db303c577854915d9028601e91991a360282450d0bd21ae10f47ad486989e213a42ac45bb99d62e8c76042ad85ea178c156455d869a05149c483138c2a0b52143c5190a621572112c71d232e4da2007c00f062633946958c8f1b0201bc8ba8719245a1a1c14f82a1053232ec6c193d71aad003e1898ce506960d24647803d001e0a7c15082991976360c6ab93d71a56360428786870e421c7437a9197044a0cf433c83e92ab108966c08d2b19ca00f40d583e91a3d003e007807d19ca08146958c8f1b024e9c91691c50e320a1c112821d10d21b42143cce5191e360491687191a5647149d3807d040a0d3445086d1043e2ac2007c34f069a01f46728313040a003c1438289162e34ac6478d8104ae143c91687190f5a0884558431399ca0d2c1a683491a864e5c9a293bd25ca0a446bb803d197616ec3d4843f0556053c18993329aeb0fd46ba55618a1e0e04343555f8c8a48faaaec1e903da254a458c141069a1ab416c83271161556e2c68782aab3159c2be555794f630042598bfcaaab4aac68f4207840e023c36854938c8a11b2680c5131a02524a7a4c0ed087e))))) (q (q (q (ReplayFast.packedGroup 6 0x20cad9858d08160214277823506660db41b7870f0c9219448ca83630446398c70c823d1c090d8ead983330ca20db472c8e17047a380a111c40b0b1a008c04284ef046a0e9470f8205044639fc1b98e73087616f41b88e6d0a220d8c2b287ad0eca344c6ed470f8816006c01180cf010613bc04084e706da0dbc7218e45074a4584726458d8816008c042801b111221bc2c6880501060ccc3878827110e51c4426830d118d1c3e040813725e6079c38786fd01ae1fd4056959f10ed163613a88650b1a209c09b8081110e4e2caea458d881221dc2c6833306e655a43c1887e881702141998373081655a43d9888910de21fc43d88870fae102413a88772ab621923ebc8050f0a21dc20284a910e91ece3d98075103e200440c47b384f601ac011808509de08d4273836d06de156c3eb823b1fa9102e04284f50f6620c401184ef046a09d4448882d08161ff2448c08106da0dbc81183a720411ece27a806b2b660ccc3288023010a13bc11a836d06de1ecc13a840b0fae1ff4416c0771052087441647fd910e21d4254887a8faf4fbc53e83a920591ece41d8077111113d645287b3104d021619984f500360c2442687d706de0dcc986808100460214ad986490ca21ff40f488911252236c4444891909a07a400d8023010a0204448886b116e236e09c807729ad224613d808106da0dbc448875b0e1a22940ae8fd505564652448c84d03d22242452c07700e620123fec4f506661f5c184884d010220ec413827b04e21ff441481ed00ea131c37e875d06a52246040835289eb1f5c27a8831911220ec040802309ce0db4277801b06de02142ad80771106390a27ac7d704f60ccc27a8339243649d48fb836f06e64c3445288c700ee1ece03a87fc89eb47dc1b78373261a020427c84e709ea13bc0e9959f114a236c3d987fd106201d444848db80ee231e040836d06de390c72283a50b6e3932452d1f701020dbc41388052b6e01cc722489b81024e2a448c38b1c89220e72283a51c992186040836f10af0e9c1d590c88faf0ccc011801b1a6a215c1a887d72b66448404147d7866634d490d8023003656fc3eb83331a6a486c2ca86c90c2a0c2c8ff834d09f200b48fd86ad06460a523ebc02d003604bc199830b02ee08dc0b98d352436165430a91ff0282215c10d836f069a020427c802d00460db400d87d7052a2184a29888308763564a5a48838102367c48e4861866613e42738645023a19643014857ab46486a348c3a521b10d46a388938846f02041b6836f06e6431485d83a71c91020644d823701020cccae18890846f215c11b81f11fd61e943e686c110c20ccc0408351113609fc90d8d350d223cdc2c085ab0a9a21bc16e886a8d23226c42b823703e23fac3d287cd0d82218444186912b55226e430889a90af2184199808110ae34d490d889ba4ea09bc20948958c1a2252448c861046e222417288d0910708dc0408333243634d442b86c303e20dccab4886510fe505443b48618666020411b8271243634d4a388857846e221c17288cc8103215c040883890af51c411bd0f12b46020416d802309ce13bc00d921b0ab608dc04294a5104d08de011801b234a139c87884ef0ab6213416d84f9005a139c00d8337066a04bc30182368103218404088572ba5218643095b3029e0dbc1b9930d08dd2186072808090af0b9c17e886e8f0302d4940408190ae486c011801b029e020416d84e709de1e0442682790ab6529413c880510ca22240f380730166035c37e87a52a2a221a3c0c8572436053c16d833306a20b9c17e827f2ba22014432886f089201cc19c81d32b3e239cadb925b0f02131a42bc14f24ea568c1a882e705fa239cae88805071601cc50b82711111214e263927f0a51206e1d590748687454c26343398c2a0b5a199c81b11060d0c43083330672229446f95951099206e40d888310b6214cad0849510ad206ead4881b120e12b4481488391222504448888306860dc41b9849f2b91224644184ab11060dcc1b8834311c249dc24a8934910724941b983710686236c93b891909322472431d30d08d9206e1b8836d07ad182e69f8ef721ea0f8477343439036182c475834290370d0c96f881b123a127c497481ba5be0d0c40d84991231206e25583428d23226c488889086870d0c305886325be0d0c4a08343126a1254492460b868623dc49284ad12810d0ead08342898707a4a22434390c20d0c261892f0d7609ec40d81ef099e1eac3b090f11b02220a261c4c32b52125424b8902898756a448e849d120d0d0e1a18921127212544984343920a250c1a1892f27e20cdc42643438686199430584c31286571443095a70d21225620c844c8c17250c44a88c7080e182c2c384951215182e4a1886106de0dcc24a89150c12182cacd49158cca130c1a187b109361e8442994572b99231e24a8818912b1994261834310c254543d088c70c12125444a48c7aa2a1e84261886106de0dcc24a8915261a231c30588958f62161c2c4889512151a46ad28690920b248c482489b8b0e163444d492392462464254892e920b240c48384951209248e24b849d1239218649e892310c212544994861abc24b7c43055e1924612b449e55df8dfe131aae6c33910993cde1b783712b993c367868f3705423d02aeec13902b5576e17b830314a957660f79186846f) (ReplayFast.packedGroup 6 0x483400c802100fe529427482d30ab1243e278855a9217082c483d4891c2637f2482c1e929ad240e1ad830e91ef09047d748ef80fa12fc0ee48eb80fa33dc1208ce291cf402c11e906491c33adc11e8ed691bf073c9c648db841a082cab848d18b12571a466c1eb247123260f89548918f07b4a9448c1816a475245ec51729d5223e4478e1487271af41c9428d83420a3245cc6c328ad22de288932c914b0c1ca54489d8a1254e203dc13f00f5226e0f8955c9133068ca8448978d8653a2449d3e31959030e00d825f1002030a448c03b29950e4e1808392800b143c00247918b961e42447c2452941223625b94d081571af4055488983da1be437e91af0eba14a43448356910f212425888e290ff1624912487b91aa210c46084a706a2232215bc31d056e0c7a43bd47711e607ac417487589d213c49c7486f807e347a15bc257056d201604194aa90032004137880490d73fc4a6f4865847e3e7a412c825241a21b22acc4f10ab121862a585aa90b7050ca9948598a8216aa402c80504e22002402c801100a104a40bc4ab102d215605a931c909b493495d483f895a247a41dc4ab123d20e681490e5047a3f42418d025047a437a416c831125a20b442c48319062215424a88509063126c2568916905b128448d48298a9a209e0f482fd010120860f694449033020c40c481f80ea1f5a40cc20b101f52b4a578dc690173adc751823b1b9d201e0e9826a900b032c2cf94fc9003225c402880128de223a402c801111e07c444b4801866e0cd444e883f0972224a0abc1e700e2055a2acc5b70ab109f6235827c86a3069c1a847fd89d213ec30147d78d7a4c7213ec61325c2050c0fd827d061a54448d547b3821e0444525434386864c62146c28d06511c3e22887d48d23010c28887428ce3161c04045d3848609247cf458d8c6a190435644f9ab22499a27ac59519c913be35286970ca50766308853e8013006c00481d909f603240629295083b07140e681b283b3002406580c9018213341b6840507fa0c2c117830d05b607642059349243245ccaa68017052645e48d4841d09ea367c55f8b51131a13bc58f44f59566261c5a58b1909df01d410e8e1a8817012404141d983b207140e6840b259a06ca205c1c5039a102c0bc81b2881716dc4fc436d83a60db2004c1d300120db61fe953286671b0c98e40098b261b2418580c9018207640e981c5099a0db420283fd07f216dc004840b06660cc427781850c7a1ab433886492b1a005c14991a9260e517c52844ef810601241eb433382ea1b24277869d066513be0bc86c90ca648a41eb440b801210141b6830d05b60cc4277840b17fa128460244ef94ce367c540440b895a555a199c30b03b2074c0e281cd0d5a183c31e81850c0a0ca2004c5930d920c340ec84cd00121ab431b86830679002600d84cd03b20c2c36485932a4216dc1fc83fd06da032c064822f018a074c0e6869d0a7e0ccc33c84ef030219240bc85d30206102c00c8031237e140483b8009235213d455c8a21095a2afa27ad4ab09ea39a49b08e0889eb52b4a4483e900ea4ab2205c01b005e54bc20544ef803603040ec81d3038a1334a8c8019005653eca9144e79c7239042e28e768817210445d849b11711026150933286e3128425c84ad18790db61fc836d06e20c341b9c67506790dc61fc81cd09210dbe0f281e303c226621b6c5930d92030406481d903a607140e684cd0cd6124c35685cf0c7a184c8bc91e7002e020c0c24351841a19d41944333861a0cf211bcafd262628aa042cae515e212ac57540818d823fd200dc081003622f2040c08128e2568c1a8801b010a202c446854d0de1020600d886a805b11a4237402383d248dc0ad401b91de008c48e8081066613e4273836d06de0dc41b9801b0222044c41c885b2ad2249c11b818121ba191430191b1125e106486286912175006e199802d00360dcc20489272ad220e409695bd010a168c27384ef110e156c2a680771be91026040833306da0dbc1b9844908de08dc0c081771aae3d547a98645074a3d7211bc409089211bc04285a309ce13bc2ad888706660db41b9823704de19240bc921b292237c2204c44908de02142d18333082649d4aa58237810213e4273836d06de08dc20c892f2b42250430185e928a5008e04285a30666008c27384ef00360d44209927528e221342ad921b0106102c2048805100e1534a528e1f061208744074409a436139c27780850b46156c35f8081066654540f787a50dfa102406b80b310ca20a418694a48817139c00d84ef010a168c2ad833309f200b41b684f51a6a0c341498335066e21840978603197510260f7807316aa4a2a1b1c3a9216d0d46a3895d284eb32eca258a9484473b5c1d28ece810b0d44111858d08160214387827528e2207a13ac40904ea0d8c3eb821d0f651f5ea3888988f6751c444c808106660dbc1b9890f1aca1cec386874b057a249cab4861308d220e409981e902bd1c3e42695a3004613bc11a833306da006c1b7827d101e020c40395b3118e08743288e191c3e0e9470b435184461634011808509de08d419984e71042156c3878351109a0c343c1c0e529491c3e04288d1081620ec09b870f109a226c49c470f844609dc4104223819e102c01180850036020c11188d1118e57041b1d4711199088e00d8023019e)) (q (ReplayFast.packedGroup 6 0x1adc1aa875b0eb21d2c8d782bd1aca22d445795690862067c1b687b680db1564010833b065e0d6c03f820d041610240ad806d1f464074150905282b7083410588fd11ae056c4744409841a082c48d88dd127e056e14185e9203d01b603f8333035e156401082af120605940f9833b035601f440087630eb61d643a3874b235e50646b2806d0cf630dc495891306da0772036c0210ab20b6c03f820b1f4a3afc3a69011041e0fa49d840218ab201fc0158019004201b4185889f02b60e0c19988c5025e0cec46a84ab1195056e010855900da0c2c44f807f0416056c2048f0b118a1ff4089833b1085102601085590c8e01b4185889f00fe08341058433053e406c12484090676210c08988c48867056c01085590c8e01b4185807f04163cc4124840906762162204c0210ab20d6c036830b05b61024406827b0a9a233a204c33d063621ea0adc4fb005613a400c939480db00842ac807f041a082c48188db026601b47d1901d049a3ccc14f882b02b620121d1c5bf081101b6105807f0056006403683a3025a3a1a1d1c07f0416083475a8e9d0042156448188db0266041414f84f702b620aa036c0210ab2240c27d84e900da0e8c9c984fb09d2180c46d81cb041608349e984fb005619fc8bc848f10590e8e03f802b00320e0c09683328707083410583831f4a0a7c80f4383841a082c1558f168667083410593631e1509360158019025901b601085591206236c099802b003220ac0ad812d00d9056e03f855906b622a416d820b0c8e192448285d3209501b603f8559004220041ad88a905b620ac0f483530eb246bc6b288af0eb61cb4386820b041a240c9e987fb11b604cc036922d0e321cfc8bb83b9049a03bc1998d2902b50cce27d802b041641248228433077e0fa4456424da45a1c8437a803d1002083410583e920121e0c9c88589188d01b62ac82db00fe0834100820b1f263e547858fa5049a023c01d80eb00da1b741c1402180420e8c199807f0416083475a8e9d09f613a452a82a10c023afa1d1c02100fe082c10684fb09d23e8c80e8a550542180482943338042234c2e0855905b60d6c47d833304f62462199c20b041a4f4c1d183328b831564010835b00fe082c18c85c11e1605e47cf45c194aa082c1068f9509f613a41518fa50bfa0cec0d6885e804315641ad83110b82008227bc20d04163a7475a8e8709ee3afa402c20d04163e8c80e8f3320a613de07584f700211e0e106820b0a1e48b438c871d0e7e465c8d1900929323c8a27bc5bf16ad0086105820d27a601fc1d180210a9e3e821d1c55906b6200412f82b280430084105801907462014199c33329f6242a1d1c021003220621c3c889098d0cce27880210f060e8c287855906b6200412f827f0b4613a400c94fb06660f548d187c50e4648b48ad855906b60c6427d820d09d227e4300952e866701fc274802709ee082c00c83cf070e0ccc1f083e7205d1e0e2ac835b1002097c13f807f09d2082c00c840529f60e1c19983e7206a092470b43338ab20d6c16d8801102602cc19945c1841608349e9855906b60b6c03f802109ee13c413d88690f0605040fc82d90d4a037c47785c1080e0e8448c840311e6451444345c184f615641ad82db24f224642ac835b00fe200447c88e51aca17049184783a2e2156610587830ab2207a3c1c20d04160b4c3c1880910ea082c106807f1f2a13ec01584e90032227c14d829d1e164e547d2487580fe13ec106802b09d2082c00c889f054e0a9414c901f272a3c92404c783041608341698809113d20de2d191a2901301fc105820d20263e5c27d802b09d2006414f82a11e4e4e54815478380fe0834274820b003220dc3c18f972026402c75b9029007a2024417c6ed0dea45d4390882e90134e441ea83e7070e40823c1c83705be202410588750f0520de067881f80420064041881e905f01bc141922c903f082c48894a48c5f17043f543339026238c40f890880ff082c10688c327a601fc1ad82db10020ccc47688f3106e09ec47c86bf0c5e20bc43b81392512133c121921e8c5f01fc1ad833311e620dc13d88f90d7e20042c4820b041a230c16d81411a6a0b6447d86070a963554317483780fe0d6c19988f30416083446193d311da0b6c4008811016607bc41b8d3511f61aec65184cf0486461a41bc8f3102207bc40080b311da0b6c958882e866701fc1ad8801123a082c46182db106e34d4490891f01660ccc3eb893a9243230c105820d00fe0d6c48e883702820b643038d3505b6090c48f81ed28e250ec49d483785b621dc1a9875f0dfe2484a3888369243200448f8071098d247ea38881c923b230c03f835b05b6200413d891d063221dc46d835302661d743e69471106e24dc482824311a1247613d820b118601fc16d8d35123351c449b893b1fd2245e2a592069187200410e88590676235446584ab1189216642188c5095a232a03fc801043a01fc44f885905e2230c19a83371086235425c88c490b301fc400821d10b2082c48894a3101a200410e8843113e00ac00c812f118a044c48acf5d047a3c42406c801101a02cc19a833b1186572c46a49118b6e243e274890e90b301fc400821d04ee230c44f82f104161e0c13b88c304f6233c36083550eba1f34400858910b101fe106820b05a601fc2acc27b10d21e0a03fc20d0416) (q (ReplayFast.packedGroup 6 0x6cc5de8b8317ba06e41788b0283732f742658c2117061b0c33281f103722eb40eb86a722721d643a8819705020b5440b82d8841f0cec61740c78356132c0e481d109323074197833503662eec5be8bd7020a209498a8ba7055a132c26680c704363e6c5be87471b16325423d8d8725462bf42108d2f1ae6364c1078cf88e8f132c60e84cd0716304a156c1d70d4e0b6414081970ea61d443a38759055a4bf46168d351425205e082821b057e205c08e800d18fe32a41508c88902f20f467a88170c8e17fa41ec1790ca20c6241dc21b0716340a412c2f115f9106626584c9187630f420c8c2e8c1b269425589ae8373183416e828303720d5a411c2711661205e40b8db8903b2bc424c8ae8902b1ffc40a8c04902f0a846a64815981a127c5fe47ff8ffe12ac24a8c06902304e499148038ffa2a1424c8a7e8fff300424c8bfa8ffb126c2598c068ff3024c5ba47b59a9a0a7c67a47b18f6212b4a3f47b194fe125453d4789961e178c5864781852a0b62371d17306fe004c37147558b3e13341a78d828e9b091c12293868e8329e447544fb8d6a4a2a226c60d089913167e082ab1e9d0ed65d18cea87671ba493b4093a83e2dc42518b86803300640498866868f53bc16c4093876a024c16d801904f2214416e82f30765024e00c80930676222c44284ab10f1024e00c83b5012609e44288803107a07b41a9875f0eb21d441a3887106a20cc444084a711150d1e0f688010166006441e8347041a082c18d8193067a1b1c27d886d27a621f426281bf0266481416c457185563d0a27dc19305060c7432f8682890319ac341447f8dda347a1dac80104be09fc00c8337066a222c41f885e876708341058824856f04e4627420187d254f43434093840209e400c84fb09d218040498201100621cc15b86c311090ade36488730b26176c26694f70eb61d1c15b888b0cfe0cec198952b107a21c443c886d02260b743a642b78cf21ff2131c6bf0b5508063fe880104be2172049c83b0e8215c497694711076024c2b887890e8207bc400858924861c9c10083b3251a20041da81ef093611fc240826325721bf43d28fea84c70da40f7880101661afc2608589068e1bc47f587810a061e8494d803300a646bc3a887b127620adc13143b5876a07bc05986bf0b124724ace873d235e1bfc3e4849b01ae4ca42d580330a064ee2100c5711076024c3c492430e82200435f85890eaa1cf43e891c9265216ac28183dd04011e26489833711c91d563d395148ae3024c4118571066e20422b8c093104620543a088011076162492381f1244a1d7c3ac875d0eae46bc3e692a7224a23441ee850306761ffc24d8201a6a645dc8b540938e82205c3a0883b103a07bc400809301ab16249464093896620042c484af01661afc427885924962004059858903de12bc42c873d04c647242b885730d7e130410087890e02035c06a824300a21fe404942018e4e0ea40f786bf0f01024e3aa8801068e080401982432762347c33186ed0f6a024c15b48598ae207bc37f87570932035c06a8033248602448bf484f909e0cd4472481da8e21d0641d881d10b224343a088f290b3216419a885f803220f242cc8011076168c12f885910bb0cdc13f48598032222c41fc4b910f120ee41d8279107e0064442483fa8e2214241dc83f10ba24dc19d883b128920fe41f893690a3006443948498b120202422c1310309210e0cf881e9083145c301482f80ca315a416c409036520ae33381b2903f07d40d94819819200ba409c4c922f64814356480d864a0cf2404c50f0cb9201658c8b5d1696556c5b047fb979e2cac5cc955b17c11f8e51c8a5914d2556c53647c199e6549476047838d4a1a5c32a476383ce01cc8fa94788e6f012c5a446f38a66156a36fc5352a010d0617a94650681006e00d95748dbb006cabb40d980360362339c01b0ce5069600d81a48ccf006c95a45538036154a2f9c01b2a3917ae00d95028b83006c93d4599803654c22acc01b21e513fe00d873689ef006c98f44bf80364a52219c01b0b31102600d92d08707006c3f1436d8036483a199c01b237d0af600d86de8573006c33342258036453a098c01b2299045600d9150805f006c017407f803613fa036cea11d6500ae33d84d2804304c433d86f30dee1f1c3e285f309b605ba00cc20b00fe156416d835b00420abc03683110c6e191c32184bf022a1ff403e880109f6083401584e90416006433c83310cfe4e543568f331e163c947438f230b020fa42b3882f007a494c9c88283188e235a08ac115044a1ff419888a302262362112c7fd06620cec42241158416191c25f86430c6e0b6c03e8801041a089415c87fd0cf20cec33f884110a21ab414181150b023ad480e8f9507d24024623950e8573212419d87fc844b0c6c03e81ab067a19fc3568581044a22a408988e8844b20040f183530eb61d643a591af04c606f415c8283116612b445d406d80420abc2ac835b00da0c420add3690f8217aa036c021055e15641ad82db00fe13a4105801900da056c0828383120622a4459884103c60d4c3ad874b057a22d4235915b2061056e036807f02b600ac1058019025e3ccc79a8f0b1d0e3c8c112922c82b700ac00c812f066501b6010855900fe0cec0ad838300d9056e157890303e60d6c16d807d100213ec01588a9117e) (ReplayFast.packedGroup 6 0xb52151cfd31f660a8c7884a119422374c1d5947294f70c6416b4a799cf643fc1d5913094db1b1442f4a4b907e08d250bc1e503c225f2508cedd1dc60ea46e849fd888621ea4d2d2a90c3601fa4b6d09d053e3db2458d57d11623ef4800496588ee41bc2374945893e2f924a1d44f1bb1250624a84ab17d518363068495093226aa49fc1eb129924f636e878292773e347b683ab1bed24e62e7893781f645e249ad4431ef524ce7468e9907b23a42498c443088a430a497c92f1ed637d41d38f72925f24bc1d583a51bd924be6f583a91ec524b630e861900fd15b62b686ac9257489c7eb49298c6e190c35649279ffa3f6c1d28fe4924b382c7fe83ab1fb5248e65d86e707562a52490c8510c09247e31e864f0d59247622b86ac9237373c76683a71d9d117e032845e92330eac7164913a226367472d83a51cc9206e7138913103638a2489c3a5074e38ba486c16702e60772485ceff28423b82484d4c31dad240634e86930ca923f622c839c91f705ec0b481dc91f305ac0be81dc8ccf199c0ee48f3954a2b5ca0a8ada91df146cabf459d8b3a4e42476c1f5033a06ca15cc6c505721a0a475cb7714a22e2c2c38fe291d306b4472c8db0e4106960d2848e91c7073c0e381b291bb0a94154900091b700ec38386f51a6523669ad82128aaf0ce416b852f0aad235e351849091ab06b476948d38a26010474748cf8a1e144c7c848cb807a4b8c462c03d13f9230e354869b0cad06d62b281b4917f3de41558fec9177214414948b5891222262b683d28f5f121c46f478fa9b20d5a3bcc889118119ce33984908ccb19ac0d444df812219920e4c50b0aca0da423d85bd0f5e137c3bc878f03910f1e0d283c7013522ce356868306960cf2458d57d05560a7c85748af9d4606b478848ad853e0a9484848a98cae183c149445f88be4b1a444c2e5043a2222451c1c524f9227e1a6814103b9224e0f580772611222e28a93a0910f030c135488580c6017c0ee4881804a04b243ec61308d6195a43dc87b1f0a11047b3487b886a10dc7b747db816a161c8dc47438a260a7c02093370e861f6c3918568905f2b345588a5505d22aca006c00d105d1b7e00686de905b0034416458d801a163243cc00d2a41120e006848290ef00349d34875801a3fca00dc00d003506de00681b68aff00342bf4391801a0e42439c00d11611576006855c90e30034a3e4617801a185a41ac00d106917ae00685ea8b9f00342e7486d801a4962434c00d2a0d219e006923490bf0034a95485d801a33fa0b1c00d02c521660068cdc8cb3003432c4851801a4a92427c00d25f503ee00680fa881300342044059801a016241fc00d23d51fa600687e8907b00348dd4333801a0cca41dc00d22f503ce00680f28d5b003435641dd801a0772412c1f31906061a40bc00d0b9e3632401d34507d616b23dac5f30cad1d4e006882f073d1d1e005800301491a9e983880283a303940e846a1843a49aa34cd3311afd1996916803d2661148e27684e50ab5133629587ac899716f466044c9a4c209c4904444b89da18021c5cb6107162d72210c01325251066023812e86832d8c5b2849916d50ade8bb878b0a45083e194833c83b7126451641d78ca205e418b41d182ea021a0e4d537001633620dcc5130542525208ec96d12ca12644b3400d83920d049f48341001a047463881d1037235640068c7118c2003463881b91ab24f6c1d28d5c83a3090420c41c988320d04006811d18e208f467a400d801a1062063c2ff17550036210844b001a076c0eb81c903a20adc10780c6889716dc2668cb8818f062c06382f71ac510861a086470a2e18041a08647278506e6006834103b6075c0e481d10a3606e422584cb030a031c20c842118da332c0aa8d630c8e15843da82b6884331c4210811c818f003406392568833003406384c90831132e99e834088974f8c1a04421843633c41218c52883328ac57e849b15f506e64498340801b0d0426581b90872106400694930a364f84665400d868210640dc8439001a224c64f4419837210d421c8341018e075c3538cbd1af633840448d5902ee31941078c71023a090c10d8ce705ae1cac6a282b105322ac2107c20f068106e61a08f75018e10646bc8443198e3694044817718d606e4977441986823dd428d844b27c2331a1a0c6990d421a0c063841906824d7a20cc4c906e2106424a849f153d10662648371153612ac54c4341818e13241a0890115190d062648cb0856f031c2648b7d055b2dec24d8a4c8507144490093a0841f191490941b99f36484c322933f1b5a11046bc40c7818e07240e881b2818f0cec7cd8105018e083c24f81b9099610645c78335193600341418d611b4a05e4328847085072fc41788b0e841f06e406381c903a213241978335067606cc5c38be5041e0bc4583420f89922e1c61e85e90d6e083c08284c9170e132c61a81db03ae07240e882ad14320a0c6468d631ade1914006428389922e1c5df830b02f24b945d782831a990ab60f482b6841f132c2ff8d6f259e36e20dcc0c7099212ac24a947106760cd45f540c7899607240e884c9099a031c6118c1118360cbc19a833b03662ee45bd8bd5185204140f89327174a2bec17893fd0eb61c34aee8a110372309c69a830b107506e60f886090681031e0e481d1018e083c19d832f066a)))) (q (q (ReplayFast.packedGroup 6 0x408ea30931ca043525ca47501da8723f6a446c88d1519404657e8ba7166e1a8460950098cee24a2800c2c1064207727fac6bf0d6630ba7f9c67f10b12eb63528bac9f8313849014fbd852a504441a4d9d81f236727d8c0f302592876354869b0cb521ee43d844514393e9e30a86529ef73dec4e749cd939a0b744e74f6d8d521a6c32a4f179f4e3ec274cce991e2d3d967ae8fcf053e424a49ac2f72b0524ce499893507c20f9c7b249e99eda27a27d9cab31b3e2afa6aecded26191ebe3d78d5c9f5f16b43f949e993d20bf45ad4acda882173407ec0fd01f22b341484f9d94aa153ca7f4f9b8ad60f42669ccd306793e1617b82f105be27d27bdcd9f13ad3bde36286549d2343b477b8e909eeb2d7c4f582fd15713db617b82f113f531ee301856da82221b22b5c56b0ad92b864448c7b10bd276e086815c80431114010459d8ace167217dca0513b60bec180940e85f70bec5704f6394da0c3a7a7c67f1d7d292e42f8a4a9e8717e41994f3790be0c3a799c2f105ee270a791cc8b07ce35aa746c0451d193a662a78e9917e53c5e74c8ade9def110c8764ee187ea4dec69b4a7f869a29fa76ec61d24c53b3e27584e30ab531b601f8c6c9d1b00f40208e8c9d7f1a7434986528bb31a9434f85d909fd3ad621a9128999f2b646cf8afc93ef333c4fb8b9505d6270a750c50926093a662a6854915c13a4622291049d1f472c41f4e87802e47ca742ce9500763ab23c0c1410f0117ae0f985ea9ccb143caac47fd89621ff2348c4470d213556360923296f317546aa48998d722de2337c66f113120fe10d883e9cc714ec3564e4986d24a7271cc43f244138be07285d2989f07a46274e2d8c3e47b2714c1f32a0912ee25d84b5153d389e54284bb1519387e06681dc980344042228f6885db09ec00c8c00818f031c5ca82ed17b52b1600b88668f0b25d45628adb0f0a2b5a1c9c9d115aa2bbc5738a2707262ad270cc2f716c9385e70a8a0116ca0bdc56e4a0785e20bdc5034e159c2a0bcc17889d69c2b27b417e8abe9bfb2fc45e184b517ad0c0e1818dfc9c27384c70a82f51a522bba70acad505f22f1a709cab51a522d6a50ec43913fa43ea181ca1d05fa0c0c5f74dfd95ba2c3418089d69bdb175c76287f28b83502c2e04dd3a17a392c1d390c69b730b9c5d34dad960252fc56c4da595d6367c56a4d9d81fa0772667cccf13a9366e2a292ab234d364e0078d8d87c60f946524d8395f22bcc564955b155527de17e82e513ed296653a82ed14b118ae4178d831b3e2b845628ad115c618ac5594d8b9c860f9c7274d879816367c5e344bb896e12ec6174d8395962c3c55f8b0d0c562b4a6c0c28f084e0a426bdc4b9145d35e66068a8109722ff26b9cead07c23fba358c6b10bc618a26b7c11508c930061b68c0089bf0f8426f4d6389562f221edc1eb13f50f661ed8dd507b237721edc3e707b639ba552cadb15ae2b14aad8aa4950b4c0c5424d61822a11440344d5d81f621da542d557095612b45424a77896229da5eec4af09522f726acc6132af5038e23b8c9c81bb038c06e81dc934b26943564d5586460a426a6c8850465351619188349a7f0b6c6cf4d3381be227a697c86d257934a617882ff14a9174ea6285d3209608ec7fe4d13a76e468a681c6bd06a933fe44f90fd241933e603e8cf9047e08e46284cf980fa317c11d8ce299eb46dc7214cf19f9a437c1248e4a8d3300f434c4ce787d23b6a670c2450472387266ec21b046220fe03e883e998332446604cd9974614c4a0083a099974f4c5d1930c998f1b7c5ab4cc197464c6c1cd43b5876a4f4a65ec2490476410a46bc1cf11ad32e6a738a6a97c7072c04d822484ab095458e4b9d97a62e745f1955b165d32c60798128995b2f04a388bfc995319540c08520994712b42558a34980b1ec46028bfd09422a023d8d58b0f61325664d8c9515d5327e25b8a2e9937326c51384a91455326e2569424992b2c1c2528a2e991b01147514c6d80863a12502d5db18da0bc417c8a0498db31b452a461b8c3614fa644d0211f8a08f485f4c7f8482091c7cc4c7184724142636c30305fe279a470c8e11d4510a6214812a98d71654a694acd86960772417cacd105d288e235943485d328cc51182e914492a6e24a8a9a98cb4cf432a4c619f3a381a62bc131005e03cc0c34a1d943a2802620c6c90ca61aa46204c53961e51c457148fd801a23f40ee4c47920241bc4344c418d92194caa08c408c2f2d6ca388b7088d305041a6861f261a185c35680ff08d1310634e8868987754941cd8c91263530de9e9952519d5276e4e589cf05ea276a61acffd0496382a381ce7b0e0644c2243c231045e13849c14469839611a42438430984f2baca388ad4905f20bc52a82ff2ac52b3e5678ae305d22c52610c9d115d62bbc6cd8ad4982324b49384c078af60612600c56f00fd2fae0e381d503052e165698663161d2de635d86b118812c865908b5316f2556c5c24be58a221454a34900696d32da465d83a70dcd2f866ec94671dd12f5635286970cad2eb634e8bac977f430472783a721952ef62f986529777443c8984baf896651625d6c56f12592eae33a91b4973306840ee80f90651294e2e79178938f294c4e38a1496c355b48c24b57801a0e825a4c02501992bee442822e95e34ecc2154a7f925a1ab253ec69d0646) (ReplayFast.packedGroup 6 0x45223c2c43721ed19966e3824b1d5d17ae11681410bd647a22c7c231107e19b4207449389c213ac2768d3b1821103e10d807d046208bc57d883f003a007c3324219a39a396c1f48dd083b3103c2db81d90d920864241d2050ca9086610c840f0b6e124c235827903b2163c69a827b127a0cec0e7800f17d633e46c692b3184e04ac2028785227107662d885b7043209e452c8483081e1b2469a849308d60cf4a5281f320da453c62981d91eda240466385e10bd241120ecc21904f216dc249840f0d9252942418d35229e296419e906d03e611ac2d18cc921721a8c0078beb06ee4acc2478c271b5a076420283ed239e0e7285cc86d0c0613845ab89131faa284440d856707d25582836c1af23f92966198832f0b62086420785b7092611ac13c84830d9234d413d94a520da195428e8611222636b452c91f70bc23f5450882a714be51c455f506da29e1b2431a8725296536b62d183d5080a0e6c7ea8a111226443c40d4acfa99a485c7c0843b1ed529667b683f5188d1e16a3887848bc346549c090ef07524412241c5b704f6168ca52945b06c6497494189090d0e1c748cb926f23460f5490d440f8432103c0f98279090620bc1a6920d24ce460434a86a502460cbc41a4483881e0cec2db94a50bfe120c9fb85e114a9120e24190c289a707cca184097812e12fa207c5b7159e09e433c827b0b4636b420784d31c2652941eb91b707ea2962269c3ef12120d8c92e908307ea134c3de91770772391c86883ab217136b62db8acf04f2124c6d6906d105d36b61ea86790b4636b252cca1128e2297a174ca5905d136b6484925d09a61f14391921e818f031c6d6521fa94a1a1c941521ba78e3b4252fca25013e25d252cca5905fe0b9452f4dc992fe25cc1718970959f487c6e4849304f241b45674dc99b9216dc13d8363243e103ca7283f51da137262db82790b460f5490d8dc9243e101456785391226206c8878fd4a43f16dca524dc98b6e372450884050a722b3a90dc5b70b4649741ea8909294a4a0cab0856724dd2b3e56782e9096652f2909c01f18a93fce7f9955e826300340ee8753018a00ba034c13100d124b649692668aef15dc38e506d9d8211b2441c0f51069109e2138753073e00740d44807900e0ce242bc91307d228422c8c39b073a13ac9ee436386c6215c44144839ca20eac87342d388a6120a10cc59120da16dc10c86c905a5483e00f80cd1b390b865658abf05c2275a86ec61121b90b4e16983390c2a051432a936b064616c442f4f7ba2f2355a49ec67f0b19164684185b7294a09ec2d182791ef6480492e8073121238948878e008b1f09ec00c858f0b2224f28c3c07303de461c7eb467d8d6e19f2889c61122250e660a58398a41301cc4e743818ace0e02901c3f507ad48064ba8d9f12f947ee4be958113010e660648398926324c47a984411ec1362e6c58dce86c742fc1b18e4285df159c3ec421984f208641778ec108ea124a10cc5b708ee08628fac07310a92f8e0e98be2a36b2c3c6cf8ae2a10747d41f283e31db138760f781e5128d076e25981da8927124c2db8271174627e264ad0bf1c8609247e24a1d84e22e8a249c5b71c3a420ca5285b709ba1b2432d861303124acc8eb861123c628744fc886907ea2d5c202849303e63252841d1fb1c3a1b242db949d23c6217c836c2791269387613c85b704f647ec90091b51c3a41b420791f713f20fd4778506d84f247ec90085b71c3a46d4202906d0a7227e2836c279297a0ba42568dac9233420c48c906ca40347ec13c85b705de27e429c840507ea3bc450651fb8b6e08628fbcae515d612b45134ae995d6289c24d8ae8a3eb43041f48ecca3e70b4c49a51ed84e208ca1c0c50f070246628f5ce51055637a28eac2a728a147267da829d1fc146fe8df82a7053a37fa8dfce41053238428ddd08d1f8a0a8486151b980260e8249ac9e5126a4ce28dbcb0d15ba0bd455f51b5a28e20ba805cfa9201608ec71251ada43206222fac01f0be945fe41f8d4c8a73549429c517b9b3a0a4a8b5c04b10b945465658b0d05c62afa8a7cac915b20b7455c514d87da105289ccafd145e12845835121838e07540c551138d3a183c176510f8ace558287ac1c5235943ce2988b56a1e3373c76b82491d4543b63d781dca09703249304f8590ca523229ccec10736324429c82d69c3b412c7c28e1c9c33167c70c50dd8c260e82825c241047e39e27c2c24b047e412a10cce4b0432437a678c405073d30d667889cd986a091c4e64e9f9d3e382a70cc0cb04d537266e4824b047e3af22fac01d035222122f7d40d1de913562fa84d50bdd27361228e78926b24d44e649e59f0a38644f382e513c9386617e82eb1695338670a8e19140121966708864a1933c9c11d8de8a18b52c47e950b7910a4982199c63f0c660cca856c1af110926b625389aca13b184c3c94333866621b442050778a2e1bca2ddc5bb045e2e8c118814b2a4d41d603b854d1c9941be33d8e4ea0931464a765045957e410ea388ab290cb219470550319b3a0a520a3c2930dd2051a7edd279187d3da65358a9b06e229c254dc37109562a6a78bcfdb1ed13c367868f17053e0aac82d4fdb9fb60a7c84c50098c8621b4804502f9ed210d47bf502d8dfe1fd2669d32119a540a69878b0c97cf2fd424c8be69f133ffc7c4829f2159)) (q (ReplayFast.packedGroup 6 0x346e6078a11103647347ea808f1a1e346c052527f8fe208ca93ecec11a6a11b290bc87b242d3ade036823b048a3ada225c4e1089549ee2448f9a9c0b3f546878e04a4df19ac9d94d5d9aba0e32918c04d0ab1489e13d8c391b3e12b4512521787ae32b2903d1a91f6545eea1b8a7099ff36748bd45d1827e518c1d084f10ab10c1e183920d24ce174467f517ba2f6504445d5035847240d28e6c3631faa0a9c2f04f2b950230245e18f2b16614456033853d080e0e7a889c33d17561a9a881c5d31549428627690fca09b1f541358e1928693b8e7338ee307c63c12733c3e907ca440a71fc81b142216744894911922227e271bcd9d06424daa702c91314224ab440d4d87861a3afca89833c97bf2f7c801850b20092f7e28485050a06401a5cbce3f1c1e0a847414b3d967a3812599d0ef172e2ccc7fe4b979d3e0a8471d83a92141129682684a527812cf671b82a11ccd2cce15090aa965328bc5578add1e562c2a2f2caa50bca367c3f1849b179a2ca45cb955b17bd17963fd8b3d28da2cca108c27b05b63efc137913b0abe033c8858a951d02188c1909489101e52ac19e83e90cf2361c95685e504224012885d08d1b3e2d6c2588a48a11b2c7c5b28b8b1e56294281fd13b04f6157c16d80cf1f7e40fc54a8e810c460c84a44880f29560cf433c92ad0422142c87b503f91d62d9261ccb0d15ba2c2c6818bb18a92481a59ecc15167a2ec4aad8c3896671b043f58d5516652a968148d9f154940a65578b051596556c57a4fbf8a9e15347df40218a1600827f3cd9f20513a067408df5055638327b9d11522163dcc3d48fe69e5716247f147f9a87a29d2252c7f9094a2e1a49fc89b127d37f644d8dfd03ce266272dcb0b15d615d4587410383a6040c0624e53894e12cc5834899913226ca70ece1d1cae275a6fec89b127e28026b1c6b5099d265e4cb89990932267a5d7cbaf286530be40783e929552f7672d8e5307c237425e0cdfd17ba2f046b18dfc927f07bc49f48bba4de22ea611cc2f0946308a781c9951b3e269a731c32f26dd389e21c90ba8137475c87a809a9af7430c150908c97133c0c76482a11d59024e0499216954f2a9c6bd8b0e953f0cd418c47f9a09a294229fc6950a7d024e3fc8093092e2e223fed03f16c91a9e3fe86a715022a7c2518a989af308c4a6391cb1cc512ee7138a85097635e25bacb7517072df45c784b516e12dd65c18b6d09562dd25c1c4a9095e2e0a6f7cf2b047637ba654ca71092e29ba651cb7b22262e3c24f8b86987b125c2578c28893b12a424e84b5187907261ee81c88ffb1ff465144298d2632a20d1c1a3085135862db92c8916b026445a4d4580263582409c6c5102508062878200988f3db462341c9886e0722654c69f1a892ece5d994bc95371b1465449fd86ea27f2330c66115364732584cb0909362c32339c67309ca479a4f8c1cb03a6489a12dc08f1a3e27c412d48d9807a2362093c015024d3ad68a090c296df2dbc75a8b7c9f7f30fc6cf8bf281ab3efc58c80d516c940fe0f78986992b32541f290f09ce707bc9fc42d387ee0b4a70dc0c304fd38266ce828e813b012404e8e731c1208f470d4cbd8092318481f8cbd0139387672b8e1c994750b465151118336026a826d3c1092e12c452750479b8e37141558dde8817016c2054f3f973645249184f2f9e5e41343d490468ce73cfc0cf8672a1df444473e4ac5a8562b1414750ed86420cf202cc1b1035e0162607d0ef181e3f842828fdc88a7115422990eca4eb0b0c19186aca4df0d2c147526b80ba31a2925c33d0696492a92ec0b30fad0d761ae86cea13338ec84c83a721414966a598236a4af0aac497524d8bea08ca736c3a51c6d397e72f8e6d074a394a925c1dd101a1ab2660d3d31981491e186855e994730342528c3c87670ecc148406980d200ba553cca3046d027e50f809f154d2d263f8885d169204ba90dc0390086378206ac0d516cd223615f93988adb15b430047b18f62486c4464673a3ce3cfc2768672a47311442174e1f910a0b1470f523582f24562856c21b045e01f485687f0844b2204096822501ea0b62919c2c105860c9c46f81dca0a33a0411d90509c47092411e8e22a4632e8c11794c700be100a44cc4b31371206644c86b50d7e3112062c0c51031487e13b83189f7f367c5c5921f163d1a5e29395348a7f1a5c29f4347868e0c425bdcb7b16f934262e98fb2955316242c38aa8934b16246844465934a119268dcd1b233119be337828e9bff3efc7ca82431bfd220600a88808d432c9c5ca86a11795489e04d8114a07f39a411d903ea44b144c2f691988c1b18344c6432783ba0c9c81850ef981e144c28491049d1f3a3c1194fd9a1de3f62910c28f10f20a446ce83ff28213f667ec8fe09cab52dc72a84371cb9296652c827e96f72e0c24c8b7a9d6b2dec24b8b6c8f0b3ad422087849d6b3ad48805113892a12ac5c44b6fa2262dbc24a8b70911b1ec44468c04a43f1624a60521b980a127425b8a98a42f024c5c74d638952358a47fcad703d623fa8e7c19f091925164a28bf0a39b2a7c24f8a989c4f389caab519596be367c5be5113895212745c3510f8c0a0a4c09e818481ff03fca6750f79c2240141218fa4a1df110421a8ffaa173027c0694dad81ca09fa4d2c69d0d4a1aa44d240fd81fa0a4a52cce191736) (q (ReplayFast.packedGroup 6 0x3fc06380df04ee09bc072802103f20de409e85e50432103467c890d034a3b3c31c864b07ae1f8e1fb8488834b069464a45e586f207e401080e504de09dc06f80ff018e09ec90a8beb23fa2bec10c8beb08d6188489d804d294a17442918645126e21ec07e82df1b6a17941d19452827b0de40fc802101ca09bc13b80df01fe031c13d821908d633e409e890d081a1f8c3fd85231d9e18e432591e70a8e1a7c1fb848b0f611feea5287f1045d1f8e3ea94a50fe231520f2ca851e5504f667c846b03f209ec90a91fd027a2beca52852321e6191407e8b6903ca2d341728b5a8a8f122420143798a8e09bc13b80ff018e0de40b381f90042039406f82190f1b09ec13b80ff018e309c20680df01ca07e41eb83f710ae3b3c31c864b0912364c0ee44898132122446f454784f609bc13b80ff018e309c0fc802101ca037c20682192405103ea3183d686f30394010921503f209bc13b80df01fe031c13d821908d601341bc85d110ae148c32280fd16d22afc2588a2086f309dc613421988d64d24aa6921922e60dfc207801309c213941d080fd235241120d2c219049609147338eae818f00840fc80c701be227c137846d24fa2e8c6ae40c781fe069490c827b0abe09dc072802106f252945cd8fd506c6091412380c7158e0ddc72c437981fe069490c8277004209ec1bc80c717ca2b1a1bcc55f084e47dca028cce834b0394010948481ff037c0fc81a5113e039401080ff1a6a47fc8c0826f0fe24284119423f9a6a47fc0a09181069a1fc4a4d823309da0c9c2c68d1a834b08fc07f846b034a09bc13b80e5080e008413d83790a82148c3f686451dea18142b6878d05be202417887fb095a1f8a16fc54705e20b7c5ca478d9b6a514c2f282a110111796809823b1c650de611f80ff08d609bc13b80e5080e008413d82e98fe208bca52856c847f03fc0d280e501be09bc01091fd03f22fac57d840708d64854648813d07aa09dc13d856d294a148c32280fd03ca2da440282e5148e2d3c2568b5083cb33d47bd8db516d21c5207fc1a5080e037c01081f908da079429c8bb3113e4c340d380ff07d9079613b81e505d2031a0f2c27b0abe0694072840700420794a52952506c5079613d855f034a09dc07284070042053c06781e506c6109c88a90bf204e39347e783790cb9069606f80e5004207e40d2823f23021574025812e847f069423583eb04de09dc072840701be00840fc827b0f1a1504291933f0c8a3bd466b893723fa12342b680fd0bca08fc404c80528e2423211fd1bf05e208fc1228eb70fc606b4785478d81ca0694137827703f20084207840708d609ec2b6caa5229e40a4a5d928b28e21afc479440fa94a33e457d823123fa13849f041a584de09dc072840701be00840fc9431009606941a6885c834b00840fc943127c2138413d855f046252940f282e9244d0276327863d0806247c04c927a8043060406f826f034a0c34324864f0c7a19440b6817905b607e413d809d081e10342b6802103ba17846318fd5125e0aac8854021830205e40d2864906161944a1580cf0bc224bc4898a11124600822b6c3fb07ea492c2b681dd0d46544a2b6c8df0cd60f5c602440f834a1944324809d181e06040bc913b01be09bc186830b0c9e18f4235816d05b607e413d80cf07aa101c552878d0ada0774355834b163a492c20786791a8515b6a15856c8f1b101c1ea81f9019e4454511880f120e52ac9258679255902760c081792276037c13781a5061a1924185864f0c7a1944235816d05b607e413d80cf0f1a10348b9837f2ad6121c1f78013002a005c27084e309ca0e848bc80fd240e203ca55809d2a2e32f41fb83d1249619ac48f8d890752369a3c6c0df04de069418686490616193c31e846b03f209ec20382110f1a33fc5bc86ab11651e360d2830d06160b6c2358aa50c92194413d856d85b654bc59088050a9a367c4754211873a35c41cd41a584ee06940fc8d33062106960c0827704de09ec0d282110abe07e4067846d039a553418885ff0ada4f4c33c8ba31c0915b60e78e36884f3a647df8fe6842309dc1378407034a09ec18885ff069a1a0433f846d0ada187ca1788df04210e6644483ec834b0694108c27704f6157c0c082db029e033c06f8211072201f46378dbb101233da108c2bb1f7e4a2c74c8d97187106963c68c9f04ee0c4416186231bda109c0e681f9039e36741068179030211b4a45839906420fd414a84e50baa0dfc02681a504220f5c574478dab5a109e0e6818103f209bc13b846d193e0c840bc913b080e0f540e78d9d04f6157c06783111bda0a543118fbd261a13b436784270cf21e341f58c0f10f60794796c80f1a8752ac9568906993f350c64f827b02f20604137827708da157c16d831127a62e8c7968a9514223a447338b6c9e5b157c7df92069a87327c8b9837f04de09dc00984e108da08cc9e98310993f060413b840707aa09ec2af817905b6327c903903f1f7e367c54a8a49095a2d7a64fc46d222a115c1a34c319e5a08e481042bb98620aea5d9cd4307190ba61748bb283cb2bf45798b0114562bfc0f295ae97cb12a464f44c5898a42d4803829f1f2106365f2818ca51b37dc1248f1ea5172c2c2568a3085d312b41744d5f9abe35b2944d42f282d4a0e04c83ce9c0b244c50883e928b63812244c48907a1) (ReplayFast.packedGroup 6 0x216c55d88951571105e3d587610f461e5c3b88087156201ac1c483ad24e615047ce8abb2b0a11ac20b86cb247a196a20bcac1157e25c40f78b91156509ce55f827320850d168a980d2827704ec260834503de035c37d86f90dfa1e5c37287a5089a063c6b1841708fa2b0c0958abc87c70f941f18f0091e714c46db45b38c9a16cc2af48eb8d5a0b0c43c48df91624652461ccb5081922261dc854507de3ee242ec18123b1020e00b801f0105211602b80cc8c37114430d4103839a040a404c2c704611fee2df92248f6f11dc73c47af847e09246a347998a9a31123c6cba319811e069f083ec81ab008413d80d508bf117c4f681e916c91b7e01080888d431624a0e45d183c6077c4f3456d8d1a46f229aca190942284a27bc02108dd12fea73917a880314d4200445f83d607c44f341e5a262079477f43778d82313a194d2570bc1090e0108476836f184c290418b88aa24da05dc091011e41fa03dc5270455008607281b700f609ec1219121017a01ec0db80bb04864f8c12a800f19f200841a683490356033c6be818b229e0ddc9828cf707563142121c07b036e02ec68b8c9d00f506de03d834b069a02ec972834904f606dc0ba81771186157c41793671a8235b452a82a119c507e62038ab4836f01ec0fc912104f606dc2af846b01764cfc007802119f20d341a783490676314c6c6818d184e062c203914f095640a20fcc07b069202ec1a681b703af075c64e41b7817601ec1a6834926864cd44178d671ada14140c5c07b00fa317c0a780cf0cba338a05ec64507b102ee03d8021039e207a03dc0e504f6062c2af8523121e00840fc81b7280602ec05e818900f64644137833506760cbc99f8d3b18aa547c49b88410f0a090c2038f851b05090e9698b75203a2e241f38cac817b07e4010827b0316243c0db80bb0a3a38a401040bb804202ec05e84bf24d106de13d818b0abe0084328906d01be243440f418b81ca090c19493e109d2117c0db80210486049419493e109d248641f581f90ab2062a22fc021024a048c27b86a08653090c0fc856d0ba2037c0db86df00f6062c8c883a108be0ca422545d1836e27e22b6c021048604940fc81b70f0215b40c591910ba115b6010856d04851e060db80210486037c36f914709ba09dc41783628dbf0084350c1f90a3b059428e41b78042090c09281f901be06da121c0211c52008412191fd103d090e010833b0d4209dc137832f08d607e413d82db061618f4327864924424fec0d98d79039a066c43886df080e2a941218ca28dbf3e6c90b837f22e6138400983a1240e090c5b746a183f21a840c2818906b64912350c1f9286205b401081f904f60cbc137833506760c4436780df03ba06640cf86a1080e3ef423693d30c3e4454a45945d08d11a86010819f0332066c197826f067609ec19a86cf0bfe11b430f8f9b0d420dfc8b984e109ca004c11987808d430f5c5768e91195915b60b281f901be14760d781dc85a30b4476e9270881f14745de40c78a1e493c3434021818e008464e40c781ca031a174c4dd2af6180a063c021018e07e413b826f031601ec13d82e902824644a8f840f080e3e142b6440f84ee09ec2a08f850d410ba6063802103f2062c0a09191031209ec1378277081e101c174440f83f20084063818921ea01ec0c5814104de08bca52827722d64644613840f13f11a8664d8b28865355ec8b440c7804209ec06383290a824adc28c852327c20dfc8ad855f248e101c00b94030c8e0a4c0fc826f00421e6413d88b110110ca6072832883cb07947fe432984ee031c01081f9065207348b591dc8653031c16d802103f209bc06f87b703ba227c09f822f0652443c27286a106fd0ca60fc81dd027e227c11780c70f6e0b6c01083292a9a1a862039102865307e444f83290621090e3738a950492090c7e390f68653008475f83291b0d0f262038c9086f31b7c1d040c781ca031a0f2c4df223d031e13d83790abe07e406387f104de193431d86471d9e491c2a081650792101c06088330fc61a8413781e48d430fec62a87af2ad1079620380c104f6100c34f83d72a2607921e4c27b0abe05942069289107a07e406f81dd116a0fb21bcc1f9018e037c42e803102ca077413b87f104de00840678379080e0f243c689f907422e8c2f243c98fe208bca1589f907ea1fea1bcc0df03f2031c0b281dd04ee1fc413782db00420de4a01822f2206542cab4861318d20e7c3d784ed0d8a3b1419e43798fe20c443c6839d13f1031e01081f9030a49a413b8141062201343cc826f04f60b6c2e88911108a0de41d888890a46191c8878937087a031c20383c911622dba063c0c70d42367c8084889804207e40c28799009a17444888379108a222420383c90f61222601081f9030a1e640a0826f23ba2bec13b82db22051feea2d91130cf20f5c79691f68f1b46146f683b48bcb13b487e931a87b34df495e437982ca48c211fc3d917b908665848a32827b143c5ef40ffa56e3192063cafd15e62b645558af929761b0ca0a402184f603fc063840d08d6037c13780e5004207e4067813d230215748ff8d350c2a227c90c842f0faa08641bc83631faa284411f83e5048e091472c43799d9e192c93085470fc60074190869f2899086607f80c708d604f469a87d503f200840729181243205043c6413d84f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x469c0488d2091531cac4544a23a2d2487247fcc7f191123ce0ce81f30365227604182949113008418c47df804209ec3ef89ce90a339441508e32906f214455e4809807a4e423fdc7fb27e628823fdc10d28351f7e56f88ff15b91c3e55f8ab50d2b12a455c45ed8d3a1a5441f88088a7b1a5416188ba8a4b16f4292439f8d7a0bfc8d0419580ee07a4360854d29b2288a0aac6bb00ea4a02070c1c503a6061a06dcfad04f617b480687df20d6036c0728e2b006e0384594907d075241cc83d88f30a7a019c38790811d4e08d483c9057055e3462070c0db04921fea06dc0db106e41f206dd05f01b63cf402087df20d617b480680cf048e227439086eb025238ac0aa83a901c201e48399079009e14f41cf84072ad504a602d80f380924692070c3a9032a41ca06dc7df20d617b4806883720fa036c4448e2a81b71f7c835804b0bda403410580211a62016c07080db01e600bc888812891130ea483980670a7a012c1cf840722e520de3ef906b0bda403413d8b288fbf1f7c83983a711111fee41b907c8fbf22242f6900d1d86008413d83ab20f641f438792c920f2417c12287df238610ec23b864521011f7e1f3907e8bdb039410d80cf1c5617b482f87df21021fec835827b20f60e9c1d5907320fa14c428b93aa8ff71fec39086eb1a3a4f8c79e47fb84761fea2f6c8f30bd91fee761868720fd17b613d85ed0ff641f22f6d0811c560eac835907b0bda3cf4624871922ae1c5c1578021120523ce0108d8520f5191e323855e91130394715483784f61fee964907a8bdb012c8b983d520fe3eb40108ec308ee00f433d86210bda417c91a905705421fea2f6c03d054e091c2f684db24a51f7e01080cf20be1f7c39086eb0e32455c8068d1d1e7a20dc83e871707560ac483590570096456241bd05f019e1f7c39086eb201a347479e876b267e41ac45b8ec28fbf144c01b82a7048a085a0cac70f20f5029e07294f080c3304480f8fc300c208e411e909518d242ca030cfc318da1c6439091770dea42d4633909f008a018485380a71c820eac85985b711123b2a053c061214e31b4390876b1f86319c84f883707aa222c85a871922ee039405390b3074a42bc852805d27461f7c2288de707de0ee476540a781ca31b4390876b1f86319c84f883707aa222c2db91d90abe148c04190af083611ac8bc87de80c33f0c633909f18da1c843b5883707aa222c22190af1ea2018420d8e4080c3029c00c8c6d0e421dac633909f1d963f0c8578c4f216606548548c1100d60e9c47990a5003a01846a293c8814f319c84f8fc318da1c843b5883707aa222c2218f511d961bd4067802101ca029c72081ab084223ca41bcfc3216a143c41b80cf1d960fa4988905a906f3f0c633909f008a42d42878c6d0e3a465c39086f50e3245dc765838f214e32447208837214a0e9485985b7277920de636871922ee3b2c7e18c67213e011439086f50e3a465c85a850f071e429c1f483f520b620dc2084c9187560e9c85990a50b6e4f12479c3ab074e42cc47990a498cf3b2c6488c6725963902648d0b507d23f0c2878c6d0e3a465c38c917707d6429c048916f15da129ca9b4c679f8631b438c9177007a1c8437a871d232e42d4287838f214e494485283a9269242ca627cfc30a2a319c1d584431c820e94627805d214931b67e18ecb0d0e42d2608d0b518da39046088eca98c7157c8ff80869823304485983e918c530467e18c6d1c82304482d825f042a1c648ba8787214e0eac1d4909f24a24292636d0b51822016c82d825f18da42548d28fc3008e3b2c7a882a5238931b642e90ae982331b48598c9123b231b4859820b174642941d48e4124c64cac27084eb182206048574c919c822e8c8444c6da4c2018c299823118da31a66b090ae98c714cc631823124c231a40318c6d86264b6a631cfc3216a00dc631905b0e6a45d404786f50e32029403a868698d331a41ad82b298d3008490f8651215d318e12f8d0520b5313e8868f50987339f488083ab2265303e3f993d2980b1fcc9868d8097d71a54366834697cb2214a8f42bd8d5a163495f82bc97bf3b045d18cf295a32b446cf8ad288e30c6423842df85be453a5eec27124c12e5670f8afa88e30bec2388028971301cc4bb4b6f90360e047ea4b4d86fe45cc27091b8965314643794b2189820dea48ed1491c32167c48e87d48317062c0ee4b0987d64862576c03d26ba34522f6c513054e17b410b48779a3e4aacaac446388ce118c34a869d092221da574d1790f092b1e010830e958338642094abda46603f22a1c4e509c2150a558c6e926424bc2265c36b09952a9e0108414954b086c03e820b1e85291e13d808689f71ad452384fa950b1e940de9240948f06f497b4a2385fa0d5a3b1c0b30b121d8a50cc13929710c060f380730d7a0c044f4d51b2639244629381c8912b27a456a89d105e62ad212ec56704b91e5e8f982fa8dcb2f54a0444c19d1a31b223ec2f7261511364668b18882f51ac46843db87b62f0c0f48a0a87b707c41ed43e3801e322c67194831a4d09f61f193f521fd09ce55382368277021c55f897103de2ac40358273154202cc1a180d702762acc37e8abb0f4a4fb47f58a5504fa2b02139c273010e2afc4b881ef156201ac56086bf1fd61dec3d18ab70f2e105c8a48415077e2af41368fb3105e) (ReplayFast.packedGroup 6 0x1c8438e91c301df1bd48cb831681a3008415940ab801e061428a8045015616dc0eb820919f244fc38e91970e3e1f1c390876b0dea03bc9cd854101a209543e78201044e0c5c62c4227801e1454022913f0e421dac3e783e70e3a465c37a87190e7e455c11383171a4d089e03e8051069a0d2414c82b125ea089c26b84d90b165584145800b0e8e23640398fe313e909569cd800f04aa329c64382a10b7e1dba068d39b01a10c5e1f3886f056b12e4aac40d1a242053c67c800f0a2a150403e82b507ce034432e931118b103461f38515008a44fc39086f50a82034462c8c5f18ba21bc0f0831681a31454022913f0e421dac3e780bd07ce1bd42a083a701a2080418b8d5f1a4e356c640886f03561fc2100c515008a44fc390876b0f9e0f9c37a8d25040212e4437431780fa0ac414c83e2856b003c28a807d069a0d2412a8ca71896321c64582a10cba0ac45a581ed07c508261a783491b59075e1a6890300424db2077c00f015606142db8515008a075c89f871922ee1cfc8ab939b00fa354c6398d6b074e0ac414c8c9d1b224bd407784d709b236ac14580f708a210b400587ed08f20fbc1fa83bd1b41075e03e823b26da0394639418581560d341a482b5030a075c67c41858156003c63e8317030a08221f1c34d069e0d2458b8b4b082e2d4a18bc3e719f5082603e8c5100a200fc66d82092722144437786f70bbe1db41d3807906f63274674814f087611bc2288cee841300fc03e834b18a2336c67e8051011e4e449b786ed19be08241d38cef193a33a42e58cae81570ad400784c1163a0d341a78349015633e40c283e30b4609fc010831687c701f41f1823b19b632f467d43e398b232f463940ab87c602ac0c2c0cf23a502ae2a081d5038e0d341a482db1ae200840c2897512e619444bf8d030fce02aa6b8c34d06920c5e18b865119390f8e1a4834f0b6e09fc01080cf069a24d40078f2307c5358e9b290b68bdf14cc2f74d2d90b2196a48ac9151e4d02369c880a5011a098208ccd2d0231253e03a8077129d351601d803500863742430c445087244a23ffc50d176d1f760418430899b0d9c266476f8a1611049f342c5858a2bea35ccc3d0ffd0baeac882d8843b0bac10e825288931ae443043cfa40a14821cbc01f002e4692029ceaf07aa014c90c8e9680a7350c9288eeb07aa4b2c6ed80532a9a55ac8b9837f1e0e3be400a801709c6139415583cf22f20fbc22480110e321c7c3b787c7072e13643ee4d4387ba0fa477943c78b621052013c027078d24869cd892084130dac10440c78a1e031a699c50d2b692e661a58b988bcb072c2f2430783f60c1a61ec4a918790c9e35183268a7b1a9429e405f80be488a260c375098124fe49f8dfc88531a8c214433383e226fc0108e72849b145c1994225849a0892698c6811fe50f1e00e83c6902719ac409494592822512193c5d5064d124e27884928dbb1b74a894d218a7233aa68eca852601346e24283d09a33012c8aa4d17aa5e2cca689cd13036a10e477e4d13886e11147494cff99fe3c8421c8ffa99ff10dc2228f18905710c486b47f783e620aa131c0d70fee098a67ad0351fb932d61559104992b19ec43b49fda3c652742b74305801604620dacf8b036a3dbc7c8830507ce3a6a467c3f511850c1679088cf1efa06d47b783051bf20eac7c78e9b1f220c146fc81b51ede14346b08f61048a031a467c3051bf206d47b788cf1f1e0e9c7bb853127ae0fd479a839b047611444fe91c2860b3a6c79081b51ede3e4428680e5060a031c64a8f7c860b3c841828f8f048e497c7b04c959e420c147c781b51ede470c1d2887b1eee11441fa8de698ff0fd469b48cf836a31fa404c46b0fa906d679081b507d63df47c88e9b192a233c0634095812a45f440441b5a69206d264ac1b5060a37e428c8cb504761bcc79a41b59d3632546fc81b51efa32461f592ca836b3c847c881b50d0e1c648bb8f8f0a1232420dacc951bf2039467a40c787c2024434380c7036933d664a8df91e423e3c11e840b1e69031e2b283e115da129c0634cd78a121dfc8bb87230f7a482c2a691a6992b3e447c78e9b1e42140c12482150e3245dc1d48c951eed33061ea9172997b0f9c2868d12996b32d47b78cc11bf216dc1d58f8e996b3d0474d8f910b6e3e3c2b38cb51e423e446608df90b4656e41d483e1197a3dda65accb5198237e41248f209983330474d8cd70b463e4479095610ace3d0266bc3051f1e3c841238f6110ba3e2a660cd4b1ede3a6c1f38f90997b49447be4cb58b6e3e3a64fc021243d0c1618292b71edd1d3eaa2877e860b16dc0728f8b24be1d3c7b092651e6a3e441828e9a8e9f097c2db855f0a460394043808306ea11ac8bc8f911d3621ec3e7876522ea34147a043059e4208e4343871f0e9e1c648ba821b01ca021c0a780830a46157c3108d35060a018414b831b00de3d0264ad2511efa32461f0856501222bb497f80c698ff0eac7b7466f853201821d9c6e9076649dc3374c6d87d64d22634c7d51c3253e482649ad896626b22ecc5d90805082610493a498cf3ad48a084372175313e364865698234eec6dd4bfb96d60cec5244bf9971609ec4c64bb7807e4b525cfcbfb176e2e7c98a8bf8903b0084aa544a3a2d247ba16ec2f105ba2b2a24bc497161e128c5754497892e207255ec3e11573)) (q (ReplayFast.packedGroup 6 0x24da35cc00f1f7915ae007856a8d5b003c52546ab801e331a354c00f11f91a8e0078c568d37003c5ab468f801e2432333c00f11f1198600789288cbb003c48f45fb801e2bea2f8c00f1109177e00788168b9f003c3a945cb801e204a006c00f00191646007882c8b1b003c2c6458b801e21e22bfc00f0afd0e4600783908afb003c438456d801e20d22a8c00f10d914ae00788688a4b003c4334507801e20ca0b1c00f02c51366007885889af003c3c840fb801e03ea204c00f0811125e007883c88ff003c41d443b801e1ab20eec00f03b910b613394d287c7003c49c418b801e062a1dec3bf22910e7e00786c70cd621621b8d3c30bf50d3e3308d1106e231d4614411f8886047a1a6c00f2822173a1a5c299054a3d341a4cf45074a3d1a19fc92f054a0d8a18bc299054a3d320d1c025257e18040d183d285170a9c0da4255801e3ef4012920e8453079c9484227801e020c14a883518d6148a10bc04722bd084e35c8497160d0336007939d019a3ec2104c9fb00e22b52100c1eb03be2a020fbd47b0a9215b20ebc00f03e6199a00dc14100350756103847e839f003c63d41c987ea16420e3c049014d06fe007802102fa219a0c8c3bf0805061600790090bfd054e2db8b2882a3003c697411f888206d2077c26724c1038e02593ea816f153c1cf407d807a143c43b407983ce48dc979402d83e607dc187402b9376044c4e5400f80f2238c03c802d00561d0400781d506961a6c0e3834d0d520d2403e8c651eda060c28d915b04e6005c2fb8297126a35046718d67196e02dc62f407d83ae01e4015800f03aa071c99e818301c501e603c800f27c6075a03cc00f24320f549f08501005600b49f18f6d069a0d240d5882f19c6322c6b68d6b1a4e00f464a402b801e00ac9df807919be4cf467d8c7d001e4f8c628937f19564ea40168cf70a3601f410286a3039e140c1d48ce924a2456c6768491002e0da404885652af24b5c2e28cee80f301e401593bf001e4f8c016933d2a9a089c63793af189a317462583d50a120a7c10b87210dea316400793e3189a06b468f407980564efc007954d00fa08ec9f1807901de054c6684079801e553403c82150e421bd41ea8037016e321c0d68d1f1a4902de10a87190f16003caa680b707d6003c28d915b002e1a8c0e78c97092255e464c84391aa102de075829f042a1c843838509001e146c8ad80172a9a00dc03e80510d46073c72480ef092206b4abc811f0872366203cc3d5006e01f411d800f27c600b46668d4f19420a7c10987210dea06b468f8d38805707240158079041231da03ccdc3194e01e40168dbf00fa08f40634079805a36fc0078da324a20ea46ca402b83920a2c100802d005601e41138c6f006e36ec608913f0516003c8b9871d232e0f5433d857c80f300b403e820523b207440a78ccd014e1ea40088d8f1b4e1c641b3852b18224d1c3d685bf1a9d00ae104807d039208f40158c4b016e313403c88d2816f00f403e823d273631749bc80798e3a465c639936918b100ae03e81c9047a0a2c100800f006e32741d4802b00f202dc1508151197e3344928815282a3003c9cd8b091aa6321c0638d48816f01f411e82170e3e1f1c0a880b7001e1a8c0e7915b22e613941f5849102a605e48fc834f018e36620a9c18518f105462de84370be102de0078cd11b2236ac046d3e109ca32ba03cc3a9193a00dc03e8051047a149c14582db0556312438c87210e3e1c6c8ab86eb0dea1f1c36b8717045214942a8825500f2053c0a88153069e1624155807d047a0cfc18b80a51d4202340c880b7021e1cec39e81bf266e1a3a1a7cc93269e326218bccc1001d09562d1834f06924e22015c1c90402152418b8c490e3a465c01b8105001e09548b983d500550c5e31083a90392327401b807d047a072418b817908ed0c5e0078c79197e09549288184839331f467e802d19ee141403e85270402003c1028cfb07d219ec18b83eb19da0da42b281c919de4d1c66f85bf0db50c5e8b9800e851700b4284937284ab089c016800f00fa08146528dbb18e633446e1805111a61c641d48d9124a236841b480910da203ac0768d53268e36aa113c02d00fa08f411d8c6e84031aac34d800f00961a8c0e381cf0d520d240d988b283af1a8c355869b0d520d24459402d805a003c28c938f23a500b664e81d723a600840ea86a90a6200b20ebd1d304f6003c28c915b18da005c46b8523086106160638cc281df0fac00740ab8a2a00fc89f87210ed61f3c077871c801f02ac0eb8ca1015606140eb8c6f1afa33dc0078201199a4e6c0e88d4f0e82359c14c93750e421c7437a91972b1e36ec38a83171a71080600781d7015633dcac792971b7e4efc6a7829f1a0d075e0eb82010413217464e4201841208040c2800f00fa3144626823d18e60f9c22191c28413075c0c281d118e601f40c281d703a2314411e8201001e1a1c64e872123a21dac45b8c768403075c0c28b1d03a2312a0ebc1d719c6061462f80ab0e82003c79191c3074a32746ad80e500ba4e8c2218cb683af02ac3a081d70042003c283936d0b4608043dd87b90e46465c6428c7d19f6336c1f391a28403168c03e8527001e141c1a683490aa2188441741d7869a0d2449a4185801e02ac0c283ab1941061600780ab1afa0eac03e8cf70476345469c958f1b76) (q (ReplayFast.packedGroup 6 0x240442f431f80b636f218ac1fb02820c5215ac3e7007e1434390871d0dea1dac8cb886f056a1e7a0ddc7a10f4a1d4437e81bb063d03660108019028646448f0818700ba463c06c45718dae10f206dc0cf01b602922b7c56f04ee09ec2c085410ae2536c1fb84071de215da2b7c571080e0fdc6b0827b117a09dc2c085410042536c2bb856f1a8e182c76882a708bd15de010827b07b6309c2bb8bc31812209c505456f87aa230c2cf83f71ac209dc2c085410c0252042d2827b01ca536c2b78adc8b4b15042d284171fc615d4520833b1681180646183f71ac21804a38802104f6286ca6d8b0b05fa3b42300c8c307ee358413b827b01ca536c2b78ade8aef5204a388bc48ae309ec13792888adf08fc6a382451da10d161a293ec8ac3100c8a4904a89b719244fc44718caa2404208c61519b9103643d892323290ffe2d8843a879b28740ec43938d3a184c1bc436da67a13721b3c5bb29490cb602b8402859b3f34adc90e0857b143c469867b0aed0ade6b98ffe85170d941b390ea84d31c7c26d919284ab00dca43420d8082083210cc2b70dda4d4208ec11d135a26bc24d89b4841b234c39087070e321e2c1558d011e92129c8c441fd854a0a2a0dfcdd91cd6382c0638e7a83470f9c8e1412b8d2a2afa07cd19d1cc903762e686810cfe083406e85f9139a217c1b684ff06620a540d1801722b60fb420640dd939a173487e82550ac210bc095851701f222dc30e82cd0586181c0df85db06760cc419b936f052a03740fe8083031107f617d802881bb008413d80dd137e30d417d82192aca15242b840f984aa173407c860113ca06fc340867f0a2e0cc42e68295003e020c40040f984aa1a0401085cd0cfe07f419886a5052a007c07c883f05ae0d6c53d41fd8042173405f843308e207f4196871a84ab06fc8c283310fe506fe0df89cd0b9a43f41e880e701be4dac0ee8817059a22dc0a6802104f622f4ac48474837f1734198829510c6566419b89e506762734340867f041a06fc0ff86eb079a0f5c743825510be22dc419856f0c3e0b2c30e807f294a0e4a12ac5b107fe09a412a41bf8b9a0cc414a801710c6007c0129599066e279487e86810cfe08340df82bd13f609fc41a841093f716c41388833107e0762347c68f0cce01321e8c0e701be1baa15ec3d10796138c15e486390c62736198932e90c727342fc89e507da173487e89fb258a0fd4a2a886293f727941f6833103471a042e682952b32068a4e6c9e507da1a0433f85cd041a27ec4e6856110be0db420949fb93ca0fb42e686810cfe08341498ab1004a1fbc15e49f59f9a438476a80c7219d27962e68331052a005c94c49df8a2e13642ad483f907e08ca0d1c02507a62b8427181a2939b13fc1e08a7e939709ec00c836c90030de44fc443384be200421948b78d0222da4bfc12503ad25ce8e38c06823f047c60046ad92021ab249ec2491bd1115e15f8cdc80ff145c2a8807e8393115c0e447418e824d2a49cc07715d524dea92930c925306c40ee48e58cfe1982456c011055623923ddc3b922ca34ca193c69d064e0b520acc07304524a1c0ac452b926a0c4c17d4425866a09fa0c5c0e50042062c13b89e4831709dc295826f1746008416d8a050c2a10943dd831303a6062a3ddc52b04de0cbc19d81f50f76037c38d47bb804207d427687bb033e3384a38834105ee27fc503442583ea09ec6b185ef0a4643f20c5c18b1399036e047809101b5062e0fa802108de2ecc9868425033e062a295c2db03ea008413d8797140a0ce40e9832f0e36148ca5244978c46099c24b419d9dda3f820a8c1510bfd0036006839b0a5606748e541178082045c8cc418599920612450c8a11fee0a644568f4a801b00341ce42c5858a220a48fca232509057e03981e70f461e9438686fd02be06f4114491d966e2474a388b26923b0cd419b8a3f167612cc59b490d8a46183c62746338c66210428b863f0b92551c21d40b783da02da47ec5811fc50f6613d802107b223f413789df16720bf4261875f0f4e22e459b48ff9426554c54648fd84de2aaa47dc7a7117123e60f881e9142523ae5cf8b6c91c736e450948e18bc6439a1ecc27704de2c9a0a8c3d90d8e054246bc5b70c8d22de33f843a8ae32c449e68ade85470a8c2b881b5053e01822b8c2a10ae122ce287850b1fa5218643081b5086e3dfa442c2bf16f121b643688e091072214644487987aa217444188792596221647f8cf490f3220c1ea885d25963222438c87110f1220e42e82c490e308e4123904e90db21c411c82471d790b1643682c510e20f9c43cd00304823e8a438ceaf04823a72436c83907ce2382162c239048e3af41f3904e801f003c1624869801e34b2433c00f11f521660078fb0907b003c6584059801e016215ec00f057920ee0078b9481bb003c06e4463801e118a41bc00f17c920d6007891c9067003c4754379801e0de2416c00f106d205e0079000813b003c04e451d801e1472409c00f22d51fb60078e088fcf003c93a47bb801e35323dcc00f1af1114e007845285a7003c16947a9801e49323c8c00f15891dbe0078b488ea7003c4414747801e24f23a0c00f1a6104c600781308e7f003c8bf473d801e4022126c00f04991cee0078a528e37003c8184717801e43ca2fac00f0be91bbe0078f9a8dd7003c6ce46d7801e) (ReplayFast.packedGroup 6 0x1514870407f80520e9c1d590c729da437a03cc4431c4d018e0318bdd2ace02f4031813300fe27ac5bf926104be09b41ec8b5f00f2262203fc07f02ae559c0e981c3032a05342378b290ae21394379419580c6547a03fc07f00c649841388b2880ff018ca8f806301de145c031807f0c7e132203fc2cf0a66082c03f856b17c6055cab391d90099055e031926104e241dc299806324c209c411a82c9029a0abc12f95671b5202f42bd815723064cfc29191e7254236d4a29891b177e471482e90550e8a41820abc1570af600a20abc06324c209c4379415188260ef420a414590a2380205ec53300c608d416492610af6099c0a882a300c649841338151017a14cc11a82c9250a15ec0e981c310b202247518fa91fa6012c0d5808f2376420c2208511176d02f62998063046a0b240a2814d250a49842bd81d30386099c0a882a310b2012c8dd815718ce1ceca8685b501790546299820b049a05420abc06324c214cc9428515008a0dd42bd81570e421dac841837a82af065410d854104e2321438f807502ad02f605e871118ce11cc7ec4711a3ce1cec325937c898706bc4944195a73a4984136939d24c209bc4bc895105ee086c4ca8bdd032a1c7a0abc26f04a61cc439787110dfe1d740ab8951098609b44ca4157820a20844e1815703ce2d5238fd39d24c209bc10d81050a822bfc50a89a91e66079c03882530e621c4437f884c8e0f011490d4705929e2e244e844d9a3961362371cc8323d11a4635e86b7188919be4a5952c8c3b09ec8244035855607f401a461b902e1c6a2e2caef13a20c0456a435d8c9e0d7226ac43b064615b2042c085096b41a458784b515f90af69a4921909aa0af4aa6956b225e44ac2e292cb1ce917167fc82491ff23bec7c18445035a0aac46987210e0e1bd408d925122360f7c039889089ab11445a642bda5965534ab593490dc60fbc1bf84e122e6004c1d0845109aa140415e8eab24a23fb433d9166857b5534ab593490dc60fbc1bf84e122e6004c1d0845109aa486489d92510b8a0af430d91191cd23de445f8215088a23a215ec5c51df2344c15e461b87720f843bf872319ae00447c044d59ff644b477e8e77042a494438c93e522390af67558efd1d26375c928867b055609246248eef0e3e15943e382bd0a9213522e2c3dd07d24944777452b9032133a25ecf63063111ce153866e88730a5429541198dea1c1c0d683e90231102e2fa8234850727bc2ba89f284c727744ec857513a108660f7826281d711ac8bc4043a3b230c4021821925b6188407590151e521d0c81b40eba5b618840fe91d9029e011428a80eb00c23c9471c901681d747642db81fd029e0a0c0da80eb233e1c14553876907aa222a141c5b725b618842df828307aa4ef210ccf0b1f323e943488f948087053c11c80431f6a32ec1588b4e808708e402181b51ff601842e282b105364702021c23900863c3c78c92db05620a7431087448087144411c804305521a447dd92db0c4238e2106d555234506e610c8ea3037202ac10c80e508164adc4368ed30872083499e8034837302ac10c80e508164cf401a8ed900221c7c3e384450cf606e47639455085e4b2c760880284334cf401a821925960f5405582ab00221c8421f844511b510fe0d680aa84333f4496583eb0432352c99e803501ca4adc0558fcf115e3f24222867b01220e14272843f1d0e10c423c95370f3a12f221fc38509ca086499e80e5256e10fc549920515362a442a78a2a887f4fec3ee42198092330499e821887cb510430e42198432039420592b7006a4b2c1f580ab087e11141f2443f815603b421f861b055606b4239461b9f9e3e5c7e4820512210f9646a88ad1f95086602480ab267a00d48b990db087e00ec1f58ed921a6436c07681ad043100d601a8e5101564adc072840b0c3e3f4c02090e91db6339c83381ad29e900d67e980ab006a0f9487385191db606b463690d507be4d4437b87c521d222cc06391a7107e43121f2c0ab0a1209241f2925121aa3b6c0d683df15d90f961d490cc815720d43b38f5510c60f940558de91aea0fb49de40ab87ca20d40558f1087cb20d47a98f5d07ca0eac6f443e58ece3d5474588351ea60f9445e861b1eb522f60728863106a453230dcf110c364f5c48a91c290c71d9c7aa8e8b106a3d4c1f28f110b6e3d7c7ae83ab1bd23d6c43180c723863d5c30dd3d70c35218e2db8a1d12291d9e74588351ea60f947af83a51eba3d6c96d86450ecd20d67458f111ebe218c0638f5707d63d7c7888e8b10c6031c7ab92511eaa4d247ae8835075237a2431c8bd0b6e218a45ecf5d106a24f2431c5190de64adc864483f8b461bca30dd26b00ba0fd463f839d0c3610d47ac48359ebe4b2c1f58f5701ca102c48a80c71e2102ae7af80ab1ea620d43b3c7671e7120d61f38e8a815716dc28b8f531d163ce47af80ab04761bcc7934767926206d47888f5311161d9c8cb867b1cc920ce45b8fc0807300fc01c80451b8d200640081fd23d520067008cc51bc11a062558a0884032a0441989c104021a04513880115061afc7f5827704da258494d8a3a9067008420a880184f21a063408a668f4315043c5c0e506c51a560f781f68d0351c454046558382573a30fd4dd21cd1876809823d2125182e2178ec10dd118061208fa48b4b013434780888aef)))) (q (q (ReplayFast.packedGroup 6 0x50416843e388a60f8a105c20b0bd514760b8851c8d0322ec16584d48c3f0a741548f0e8c03187c34082470c0109060558711048e090478547119e3a08e479846d1836a018414d82a28d5b2aac56c8afd068625e221ac6ad1ed610d47c046ad888643e2351c1c303a61c6a340cc7120090d2e1a589268c8b2c343228a33095a2c02326c33116c1191619d8b1509562c02319c07712a90b4e1698a0f0d02282a2e2c21b1c310b4e5048a0b095a0cec1004235846a0a1e13c8c26846b4d242dc92cb0b620a1c2da94a5186a11dc965921922e60dfc46181891146004c00b84e1080611b4169930d046916f6025883c850f16d4143827b04f22874a9f82bd294a25dc8d685c48b6b4d2496585b52a9a486415e837f22e6139400980170b7a1b143648aa708de2dd48d4829321fa230c20a814d0a0d16f6480878310be16f435694a5156916f645d91a88b6b4d242bdd54d09b90e4e1c986528a7f0aa41538f1e8a0b2a9477b447ba41a186469d442386b22e447ed437795ba0ddc58543b7a1320a84a2842d59a7611ca043c69d14fa1d4c16a404381ca021c021864b0c9a16dc20a8413011a209432a86c50d2649541a7413b87ea0fb2021c5b701ca104c02189df0cfe18ca021c5b701ca104c0218087011a04ec1bd817b12e63864aa5413b811a16dc0728413082a010c7678087003203843da95b117aa195c270958508060efc41286dd069d02360728083008e469402c812e808716dc29180e5010e020c95b81770c8a19440b580eb082602342cf8ce524ca0a4c2119265256e03942a0891d076e0a8c021897915fa1bc457f408d8afe023433a866d065e0d3a046c57f01ca021c23585b70826020c29180eb154e194432281771d9e0a548ff91c708f619dc70c91c701ca4adc2a0808d076e355c021813a876f0edc48e408d866e023223dc0e52a9e104c1df8403039a1232211cd572042010c239813a876f26245be86f116fd023665d82a303fa525c16f400789d6138429f8bbc800301042bd803927c615ec1db80011d6600dc6ef4001876e01041f7857b0072001c01b808d1d5616f490c8b0907aa3aa421b8000811b001c8ae8037076e01042bd80391d5a02346864007876e01041f7857b0072371c2899219161237741ea8dd5000e19ec8bb87bd22dd0ede019857b007a384402083ef076e383428280391c1e19ec90c83eb22ce381a1dbd33f0071000e0b2817103b90006001800108f6108c8b683b6807300e46878e0300663a922bdc39701ca00640208031018a04b40b181af025d116e27084ed0c220ba20fac021011207d442c4041a276130428f8041070a13a499e845b256e240427184e10dba1394965803107d616d423593b3069e1fdc02d845b008216d4260851f227649f499e92b712024b2c1f5838509ca11ac578857b276606e427484e309c21b741a7833505bd16d68ec913a8af7344c01e8cfe80833a540208e8488b744ec072857b08b6104a2bdc57b0982147c89d92b7006216d400c8083018a071c3518c9108051a8e99e84ee8b6b039489d457b90ba44ea22dd13b0982147c22d827b256e00c492f929909dd116e89d84c10a3e4b2c89d84c10a3e1b2495b827b006247640bd91a500ae54fc42d837b010622ec92f83eb08b6456a2b2c1ed06a61d7c37f87f5098e2c6a22dc4e50a361b5c75f886108b6122c4588b7a8a3f3a34752803b1e25144614f82cd1c6511d623a802881f703ec1a6c34d086114262ca859327b1141e07385068993432c1d290e488cf057c98b4115822a0772220c66325cd0f364e4925b13a5064e0c992e6877b0fac46143bb96fa26243df8b5e873f48ac26e437b86164762196c05d06590dc601086a3059f104c20a83c3080503660a180d908cd0b362e680dd0c050a5e322955f06e255e41cf855e85171914aaf85310a5e522a144c531230509360a08d3c832b07ec18a80e11599055e19c8934815311dc014407f81121ddc055406f86660dbc5384055811202aa014cfcd1daa00f4101807f1c9600a483180e5003202a486f85b723b24adc04184150de6156c2918ecf125a53b485e83d5204a147c863828b0a2a0154870806f0e321d943de922d111655642f486791082438a037c567011e45d43d686d100de0a2418d8297212102a603f8e4b01ca418c7e685410a1202a476a807f1c9600a4870815707aa4d048cd41578ace3f3403f8e4b234655843de883122ea016c68280f304be2e8ca2440a99daa418c2d184150a9a43847e6803d241602a415a90bc81d3020c20c40bd8fe236f203fc06b00fd02a61f589f480ff03a487080a9017a168c86f90e30a0a01fc72583a9218e49448678ed500660f842b28d9b00ea0b32054c07f1daa392c86f83a9218e4944867809100664f8c05581ad07be02a437a8721042a3f3205ed0e121be438c282807f017a3b5472583a9218e49440ab90ce81d3392c03f80bd1daa00cc9a483d507d6433c87085650b6e2ca48248523204a40e410280e921c6142c0abc67b08260fbc8b340e981220da49f180ab035a02a437691770da20eec39c80e908f220aa03fce4b217a0e9c03f83cd218d02f676a80cf1c9600a401980bd07aa0fac87090cf012215142b286ed0dee45dc3e283bb0e7205bc23c90d721c647c4abc40bd9c9600cc0678fcd2692437c1d48215218e1c8492886f5219e) (ReplayFast.packedGroup 6 0x386410d878f05e22df217ec2e705fa0cdc13683351456247454989630d662a340f793d085fb0b9c17e833704da26ac48e81e116063fd49e84669a40a195a17ec2fd09662bf217ec26d123a0b9c17e81e1272d0bf625989a685cf0b9c19b82fc85cf2a3c173866914290b9e19a82e717b119a619d8c2b00ce19a49fd8c248cd3126461943f383de3f5c542892a87e309dc17ecbd928e230aa10ec06723d102e61ec8021043a16dc2a080b9142a23443e887a71172284a05cc21d0b6e02e4173cc2b1b3e0bf42b440b9843a07a41ec80210a8223442c487d10f92209c04094810eae46bc16d82e715e602e41f883f3247644946b2838920661ca43be866926a611e44718bb3183919a61ea88c2843b16dc2a08bd9043a265401083d9138616245eb81eb290108762db8bd7019e104c10e89c304fe167c06586690cfa0544535467d95b201d45ec81ef0ce70e2498446698b6e09fc2af81f300ce139c3348651061625cc135466980ce07cc8c091fd106e09aa10ec21d15b1119e342868b0b5508760a780cf08ce16dc2af81e700e2150413f891d0166035c37d86ff0e1a1cb43e8821d0cd2094c10d86730fd61afc5d38a1906123b0460e4673975228641848ec1183d19a603881e70166035c37f87d11e662dfc79985410fd61afc5be44678b6e10541ea807123b21504136846705b63ccc4fb82fd17b22f5c35f8893262e0e243d181510ee22ecc1d7846f0e2a382a233c4670ce6104c2a086688ce7367c61546698196167c0f380710d821e3c332c21b04d5119e5ec89c317ae1afc2334663916e0cf2315c7e7124112565288a4d092a293a2fac06722bd169639b80671a310e6e228839a86f317d4747405d80ba0de2282cadd134a2aba012c6c50c2a10ec3358669116e0cc419d82db0cae14140178691165200941f6922f07870b6c40081fd033a0aa478a83a71e2500be59483ed07861a4400c81a90b4a00ba10cc219195918962a688488c3f17143c745f1864e217a10ccae504ee09e413689a117fe247403a854d0166162410c8bfc8b83019c71445a9a592191c08f45158d961ed208bc515245a045c390800b0dea16a208dc709023516a61f3929e8b17162c7368e3c8b170e9c1d590a28a13175c284411b8886046a20cc06708311406280858a8ad315a4518833b16262bfc2558b0a8ad32bfc2568b0a8ab3019c4124525985a0bfc57e401d8026007411685c08a3b161c35f87948a131144a9d8c808a030a3c28487ec874b05c40ff40e980ce008407442b185a24caa02cc04726b201642104121a00e0ac40799135220e47640a78177030205f40da90e903fa1404090912f09ce44dc1d2911726ae11442768de707fa1b5a280d13523b20604874824709ce44da158c50100b6414c02e9117226a47640a7818121d208e40fe851d21d207f411c81b5031a441c2b481210e3244bc8ab9033055e0ac437480608a3b4b2c1f58501036a3c240d692cb07aa449c04888d88a03106c89a44e78b6e1a4225ac62509ba1912246c50f294d0f3601089c9139e16242d487d10eae0f34203815705a500ae3fd802a8913130c210439b87360e74276953a88c7199412382451bb5014e0298f04889f269c2278962825f03d497c8067025d0f7615f8b79092d0a8e15186d1054e187a1c1d05121ed0dc6995868105a1055e0ab833b09690c0603393fa82cb0c044eb415782ae059425b8afc82cb28bc0abc3d5193504c6679846c824b2f5c033833b27f62512091c33d1c42402c18d859c81d7055c17d40c587ba54da061cdf304923c6a04bc84f0fd9019e19a81f3024a048c19780c5012e019c0e680c30706124c2fd406780ce031413881f3098605048564067818a019c04b8123024a07cc01080191c3609fc13384c302ce04fc1b84097818a048c092809722b613841c1851c812f059406281f30042006407583ed026217c404b80028263073426140eb8a3a048c092802100321dfa062c12502461e042d1802103e606bc292833b065e06ac00c855903a603140758179091a16dc483880f295616e42d888c30ace0fa43a9862b27c6456c1f585010ed215e4019803d0f7a37ec09884630ece19cc65184e709122cf2315d45b00721da2246c0eb02f20b6c0108019024604943c08559018a02b42db812502461e042ca85a306760cbc0d5802118a6333c56892011f66198c2f484ab15ba2abc57a81ed06a619f493695cb096a1d7c8c580330eae2ae495340eb8042006409181250f02156406281d30b2a07cc0d7852506760cbc0ec90f505ae456c90c922b09c21394a52942907d618ac075885b091a40a46c194711281156601081f3024a06bc2928019098614742ac8b0903b11e060108ac104fd1dfe06288c28ed3241c407820d29551d9e33991ce8d23010c2af447ba7c6076216bd2eb24cd04c600c8131118613843c041f188f60b5a0a1c1f103de2672033c7d50286048c09280210032019ca9280c512fd189631280288b2b1654443415583de055228fc4732b75003e0e5800e899b18444344489840a1332013c56b0911005600a80268983130428f42558d821a42022c04504a916be2d794da8c63146c318474584ee48f2284c27b0a111d0e1ba8b208a8f07342a3409d839a027239cc4731af51c7e43888388e23039463145eb85b61e5a241c6c50905114e2b587e285a3)) (q (ReplayFast.packedGroup 6 0x8cc11885ed19d6007c15f80c51d7e14849d9812d23522dea062cc9f0181028e06080e504ee0b6c2e98cce8123447c88483a91cd500ce0108001018209dc18782af0142462c16d83eb07aa039413d80cf0ba606fc2b48033048a3fbc7fe8f9f06d2024410280510a4e4bd406a87290dea1df437080a3018a04d4083849b06ed091634388cb0e32447c34b9040806f02848c58001018209dc1f5840701ca00846ec8ead1dfe092401b83a9048a549475d8527061e0abc36a41e58002030413b82db07d6039406781e5086e37642188eac886f00041f580cf03ca030413b82db080e039421b8e9f2a4a342221bc001018209dc16d80a107d6039406784df1cd610c61248fb2862727b46cf89e68183030401442d585aa15a2060c021018209dc49a40c180020fac203827b1a4210c413b80c10a322ca42ab81cb0386074c14b95b109220c4c02583bb01710c4e91580c0848b3ba488480c71fc90306000843109ba4f8c0108615080e3484ac491e304ee0fac06f80e70aba4eb424580c10203320c1a740c18aba137418981dd0b9a0c8421c40a1814200042038277004209ec2b487df28e2275c57a81e929e5028605082db01ca09ec0608b291c41030605080e5018239fc12290028183039405082470496383a050c2770142188413d842704f60284310855f004211dc89840a18142000413b827b0ad2101c01080d501821f7ca6094450b0e1d7c47d8af481ab275c6cb89ce818307a43ef40a18182000413b810107d60f5407280cf01aa52ac0508e7f1bba383c73780910d322e5c15f8ac68143039400080d5080e52aca9280a11dca400a050c001018203541cd803301ca52ac08083eb07aa033c12491372246144c04884370356028c3769175210e02843c391db0542097c18d888d216110de00083eb01aa09248918101226e0e6c1ea8021019e231437a8721002202247c6439b9d62092478242838a3209ec2ad85b327c223b4421833b09b1035600080c104ee146413d855b121e2ca42d9856f02020fac56380df01ce09bc416931b17c6012c26280d48183039413d828321ca2ca47108001050643940728ed907d6434c08083d5019e393c019933f01810a0e07280011c9e040487484070a820a0c32284b50752432c1cd8c4721b61b2c21b8cce850703942528e4e820303940808e4f052e439414184a584923f42141c101052e43947e880011db20394727803307aa033c9f180ab035a0fac869809101461bd4390920a820309ec323810084874a347c64101804236140728fff1cf644c412480210002361446b913107aa3c040678fff28ea4212060c09121d202ac0d680a30dea1c844698fd080035534080827705b609ec000856902ae1212000c101004209dc9a480c104863afc27780e5097a0c3c31088c30ba60afc000954301ca008413d8b330e0643bc14180771c1639e471d854d07462e2c2548b72890b2bac6cb8ad48487327c08040c1804211dc12181010c9e553490c82bd269209dc072827b0ad20b6c46180c101ce09bc38791a9105a170c6138c530aea12bc28242438042040413b80e52a9a0c3c90c93490486121426282bf295512169a481012a9a486432780e70042230c15e8277061e090c072913b01820fbc01080cf23520afc416880f07ee545c1f48c611bde0b4c15580771ce1090e5ba95130cd60cec2524101a692039401084850486141c080846e8487090c0ab85b48487090c2424507a94a09bc2434485a69215ec0148431804209dc17d4101aa9a0af446180c1269200841c6814d261a04042eb847708621e0c20184850a0d15262a4854d0c89196e0c6829728b518fe14b865a8c671ebc2facd4326e1172e74f8ffc87e701cc1f945a98a3248422aac5f522b1154e90489748a8716dc7674495a596125411a85530a860fa4707455387d239fa2a1d2cb092a08d428b824707d2393a28bc1570469125611a815708c7118c878442b9eea3ccc4ea82f315b1102e3198568877715f4430428385060b4a14bd2db0b6e0a5a16acaa9290104464e486f11291043ea11810f02222942091c12310150a5e31f85170ab6277c33f916880f301e4055428b83da078c4b4422d9a8a3c4a113c7410051034694c828b002e0a5a012c025044e0cdc06883190aaa09fc2b78025066e034418c822706763bd4198855504fe14cc536866b01ce1ea2068c227066e034207bcae90f0a03dc08f4227804a150c16d83370a320cec113826f04e2157c388830b082a0fb404493d70b522da48ca4227804a150c19b851909ca0cec18783112a3e2e6c00f865110b60b6c57491950fe222c2017c7f12a3d00962db855f0aa61b1401283370662146427285330676170c90295130cae19ac137802f0522102c0ff817312620a8c8ca402fa106157c0318087062602ac498822704320fb49eb94531b6a0aac8ca4025866e0cec19885b725b6154c133826f0d8a1a44299805f0a32139420a84130b96544c334802f250a21f421583bb05aa3f6416f822d010e009216ac2d503f90eee362887d08561bec24a83bb1caa12b41228abe805f24d40ff822d0aba00ba37dc6c510fa10ac7ec867d0da351c45af455389ca1b149308ef52b26007c198829488eb0bec23a447f84f600642a9847e8d0b1fcc1a3467d85ce0bf45eb86c1134e07b457e88c70a9a1f6c03a891d1826) (q (ReplayFast.packedGroup 6 0x37c13b800101ca00840038297011601940cf81dd00560c3c160814d010a101c61d89f8810b001c14b826f01ce037c0458065033e0774015800f01ca174c042402b812200ac042c02301090246045818b005100ae003829701ca30d4015406580ca0294015c3d5011606ac003829700020394067865b00550196048826f00ca001c14b80e506cd01960488007052e000407289f92a86001c0118277004245a41d0806501d600a2048c091080e022c003826f004609ec1979169199216840c240918122008c40a4091804209dc18c80070c6e190c045802301220f2c2b5832f0e7902960118212811709dc011833d063603940008039000e0a5c06789f91216550c0458907295603442ce408b800203940038297124a242c4fc80f7039600e432d827700460cf407380df1a2a1c8437a808b0cea2eac5cc9441029a518c06080da8117039c00080cf01a2036c05283f5011655cc2e740f78002196c13b8023067a001c14b80e701be039401080cf03ba0c8408780f713f2242c49280d126222462087c007052e073a061c0c31f0d03dea528319061e18dc16c40d187aa480c4614007804209dc087830f01a20394444861503b606fc0a681cb029603dc7d386af02560414137827b295615a409a850509e2001c1c483cd102207ac56d887f1559076e07b81cf81ca0004aa189f88297073c0108277021e0c3c07b88891f4e1abc30a812b01a2041413780e701be052c0df81cb026a13c400383c90046008413d8e5b04c6055c4088ae6826b03dc073800101ca04d20dfc0e701be008c13b81be839f03dc71741bf83ba130c87682d882970ed40a68e2d06420772087c02104ee03dc087412b85b6137417d40f784de09dc010827b0abe04ac07b82db126a17ac30a85ee81ef04ac137827701ee0ed4563802881ef04ac13d855f0c42148c0728001007209bc13b802100520c3c31d8cd92132514476f80f7074504ae13d852301a2039c06f800101ca181438d832103ba053416087171ba6039c068827b0a46037c38d83210c0a07740a6871704de358c000865b0a8209dc07280211c2e3b7c4328be128a20a9c0a5812b03f1052e1378277004209ec06788c307aa0b542e8930481a3000408f80d0821f137417d802881a309dc010827b05ce0f642158589021e23e4040827b05ce008c068832f0a9a08da068c27700460cf42a080d104de039c06f827700020394010827b057613741878e2d0dae15f4276819f026b1a6c4fc40d1800210f4068827b05ce0f642c4802104ee10ac0118ff50b561f4c3b08fe9021f0f6413d82e704ee00845eb89c3119a2b62068c001087a008413b842b04f60b9c2a68cce80ff13b4299908a80db215c44a402380da327c137802100460cec044806d0c9217dc13b8001066203441eb83ed04320b4c3d9807e81a3008c0368637116e192446b800101ca09ec20089f880ff40bc06f80e70dae38b4187406d84ee008403f82fb067609dc010806d020d01fe01185f70bf201fc2198021067609dc06880dd126a1a94a0685370bd501fe01185f70d8a008419d827701be039c14b807f087619b438d80d1126a0e34ac440d181a2367c083407f8c2a18d449a802880470084011827705f61b1401182db04ee008413d92050cae11bc49a84831d820094379402384ee008c19d802100da222436284811b3e32e2036cd9f00fd008e010833b020e09dc44486c50676008424080230a6a2712011c2770676222401080d501121b142408023227206d407286790002033c03b8dc51bee37ac01f850b255a3792011c33b04ee008408388890d8a0354044827711122b1c30a81b507aa000406f80e7126615ac08781dd02660b0401184c519760f9c744806c804709dc010827b16ca27b40118b8a825b53840ee410f88a64a0a083c0890156035608788fe81a30cec03f40c59812367c5e240c180023bc205fd46b0b4d024600083d6806712cc4de402b924a4c144854001804200041f580330056012c9f084e908de037c07385bd13e2130a015c26f005600cc05f8c9f0c9e000413d92c9004209dc048830f01ca101c051878d2351028e07380df04f60f4440b86b8805702fc048803304f60a8c1e8802b0ade157c325863909a900ae05f80910546039c06f827700660004203802108de028ca15881f03ba052c01540bf81ce037c13b80330002101c010827b0a36361494c80d1002611dc2378641039e0cec01580a38a7205346ae81dc80570394010822f126a5294055802b199d028623c94e303b6126c51a409184ee09bc010827b08be41140488b8b16ca2c7c2a684168123008413d947116ce11344f34037945a394c62940338066030430e803704ee33ac5634037818209dc010803311ae0a0c4df85b32456005c99f856f0a820b6c13d873b10c20f641f88589010252045eb4033818209dc010830f00660004051837d0182101c13d80370bfe190c13781ce806f00cc0518031000202841f5840701ca033c33c80dd186e08448c5809122de1f0c3e286f50e4615146ec8ead042a3bfa019c0c104ee2b1c051804b03ca22c401b82bf0065028e06280a30002456c060929907d6101c75f84e509c209dc0108ac70c2a03545788861273a08940fa80bf046503568c28c371f5e1182051c00122b6139427080c101ca4a641f5840700420f6412f80a32a4a) (ReplayFast.packedGroup 6 0x26720a5c0011325051e00089b4827f00044cf41358002262a00cc001003104ce4b68fde825f3f4c12490e6825b3f1415590c2804b1bcc14b80248257127461e8c228247221422b400b8eda002c6e041158d921e4c8f182710821043e5ef846c82071fc424982328203350ca5540fd85e20bd432240fb80ea497207cc58b213638d484b40f79a3a40ea079c1410106087206cc1fb08d6184c06c40eb80021052073c39b1bb9039625f8a6a817f07b405f40db81f21e7a067c0cf0199020e06d8083148e019c0dc90828107036c1ea80cd065e291c13d808304e20ac493184ed1139020e523827b01ca050404182d681cb09e441740db84f6020c072832f051e291c03381f30282061c27a827b0106039407380db0ada1b34709846d080a1f02073ca4703e61b2419785010ada050427a40e581ca09ec19d80cd0106463c52381f300321644180840501ce4cf4664958707d9039e523833b00ce0c041518ca281cb036c5238279105e09c416840db81b60394014827b0106463c52380670372101452381f300ce09ec00c832f0676164418083ed116a1fbc1e984f3052a0a8c2c6939e81cb291c03380e5037224c406f40e5948e019c014833b04f6020c99e80df0bfe11ac03c40df96fa367c13c8b5e81b709ec0418a47231e07cc00c85910676067c40a40d18d8e1202067ca472b0a10143c9846b1bcd03362db92cb019a291c13d80830831033652380cd0ab21e4c30791e3213a09ec32a808322f2123c3d840cd819a291c10c846b02ee1b2413d83c71186020c39d8079086a21ec31a80cf23ca091c06881cd08064d543a3916881a32bac041918f02fa00642c88c9a819f0fe42298666819b291c364827b078e230c035827904e2020c1eb83f507f2216c13e81770cce1cec229869d0c2a18d43f4887b10f21ab203cc931275a01e2064c07904310316025812e8183295473081f71762108c5b240b983c60d62052c4050abd028e44080cc8143019c371406d97021fd201bc293028e484a015c02102e205cc01b402180560c3403691ff0042022e20a80a1082500ae010841507d600ac03393e3006e11ac9f0933f09ca24042418085a7660d3a01bd3e300960e7a015c037004210541f5841300da00ac045933d0109022e235808b0faa008420983fb00da060c6418289294a0294320858d0cfe028a052c2a309060292045c06d0042104c20a83eb005611ac00c84030d3e165c2cd86dd01164cf426b818323fa123c08040a594422afc2598ac28117008420a83eb082601b401584030d3e11ac00c808b010a17648fe84910af900ae23580210032228c0248385267a4adc08184e50055028e2a88dae80db01b4033804b22bd02861f58a5881232de4341406d8042006403680912586028407e87ed156213b4272832f05720d3a050d2c315990246048851b0599024655383eb0042104c048830d06162962048c06d154e0084209808507d611ac0c191fd01221c5c2d78402806b00d405540918042104c09f878308060e84276824c81172a9c0108413010a47f423584e10a320df434d8783059e0e52042c3eb08d606041c292b70f061384201832d074101b601084130192032c0e9881d01e6060a032c271090d0136289848c806f062495b836c80572404578402788da00a2011c00104fd00565c994711741001e5ef846e80030054461800701ce008c13d802706ba037c01583e30b020b6c00a8277000200841fb83d705a603142428829178100ae0108277004e0c3c011800704f60d7413780e701be00ac237930d19960fec416402b802a230a013c001004209dc00a8037112a0f5c13b8021006e0054461802b000e000407283f5004e192c0364027802a230c1fb802b04ee008401b89350c2a001c07380df004e04b201bc00121060054003803711860fbc2b7802b0c72192c13780e701be09dc00080e5004209ec06783db05a6031424280771c9e373c721803f2a2e391c01381dd0266450c5e18625166100de00a827701ca008413d803705a6031483a8484806f0004841402b84ee008417d92db193e005400080e504f6109ca238e4d05a601dc6104015805609bc07380df002a00dc36f84c3035e05342fd4037802a037c36f84c304ee008401580371d8224d400384070002115422c804d052e319c05c404d80021e2a01bc02b080e001c137802304ee008413d8036802b00ac203800704de008c13b802104f6013400a803786ba0c3c05193d2802b005401b8085009a09dc011833d0356000432d802b07aa039c06f80e50042033c76089350fda0192042c007004609ec96d85231d9e15bc33b857e80cb529482289091eca4c1470083ab1f89013613b8037002a00ac203826f00020084aa18c05009a0c3c49a8ef50f1501360158407000e09bc07380df004609ec1c6893706ba03ea01bc0150056101c003826f004609ec197804d03420c8401b8065071a24dc1ae834c80cb00dcaa1831b01ca000401c83d504de033c77a8e3e806f0cbc026832104ee008400a80e5000200e401583d50046033c2f593d3061e048c0508036809b09dc01089bf01ca000401c802b080e0f54003826f01ce037c011827b019e0774354814d061e24d42fd81230ad22aa43d0808129022b7200ac0e50002013401580e701be008c13b8843002a0cf40d38351022900ae27b800781ce))))) (q (q (q (ReplayFast.packedGroup 6 0xfac17641158bf20dfc03cc1db0bee17e44e5847f00f23d3c330811503b1076e2fb85f913961d1a03cc0790e8e17e42fb834d13960b5203cc07903ce01e42fb85f9139610cc40e91d8817b05ec0104079852e23940ed85f70bf20cec1748d5908b6185406e91ef03ea09e499e80bd072e4eb403c88a11fe241120fac5f90bee0ba41b382d501d60f0421241e7852e52720edc67f0d8a076c0e3885f05be19fc0ed86610b1a00a20efcc1d1836126c54441db8bf217dc4e5841528e217dc2fc89cb05ce105435f81c7069a0cec1268cb917964bb4921872707620e24937885b0eee0fcc4e141c996fa1b440e3c27905f9070e0e381c3174a126c52d41c794c6126c5dc41c383264ba454541b382820b5a04fc09f0575066e3158752810f1a4c04340d9861a03620ccc8d7044d003e0e1800e82430484741415983ce05620c2c0f51151021e34f808682db077c8c64145a37e05120a3c90d278504ce104814a823301cc27d40df8a1e48b41349252812f0f440fb40938002008c04b811903e6019c19d8093061604cc3cd80de826731a40a88ca28233025c000806702320cec40e8133116204ac180832f030904ce197830b03e6019c3f6828f072e49a2095c59f05a9046619d8092812f0cec04980010ca2193c16a864903e60084185818102da0b6c033881d0196167c04b83e30819027679f8e191039024e006800105b6024c092825506aa1d6c3ae87e10f9a02742a781190582091421181468233049403a81ed0f1e086c01180df9c320b5204ec25506aa1d743e68c3f04c615244638d5500ea07b459f861f182d024e188800d00020b6c44b8093028602743cc8c4517ee076c463808100ea4c745a380c18b021e3c0568664813b050c0f98d9f17e605349e887db165a2f44065889f033e12645f44093801a000416d854f1b3e024c5fa8695027d024e6cf889708564c5c0f787a30c5a0302006c33b05b646d466784ab093e0c04583400184e2019c0f9841d001a000430d82c30baa01062dc83fe80030104006830b00ce00040f981b30602107419d85b70bfe1e34185806706b6168c16d81f3029e16e42d884690bbe54bc52a8fb30a9e3dcc1c58d9f17f201d42b24041801a0c2c19d806703e606cc2c9841d0b6e00040208405080645149cf83012a5e024a020c5930616019c1ad885d03e606cc2d181ab17462fac439840503920af41eb913b184e516c3b4400d80ce0d6c000885d03e606cc0cd8199060210742db845f09a20a3c364863d0c9211ac2be800d0b26101404e86ef08c100360f9806706021b2419d800d2352328a000c06703e606cc0c783010676117c1ad82db01be1704185827100d601040e392cb080a216c08c88050aca000208cc85b080a04640958d9f161e051c5da8c190ef22d02095c6b706aa1d643a88d9f20460a0c22081f4823304945ce86b507b212643bd8bcc8083117c2db806703e606cc06f86c904e21704180830b06761ee41e5835b05b6053c2d883bb0232010439e840880830104664811e82330c0404940418ac6010436485a30256184c2b583d7042604643ec8f888233516c75c94c9026615e408c87c2825704ac47543bb85b610141f688b50cc2047c46f40df8b720c04033841d03e60d6c188845f04e238b419d82db0bfe0eec06f88b10b6220b2230c2bd242d117e03388f2845b019c0c4406f86de01ba088c11113ad01be199822d00dd11661b084d488af0d84227442f885e408222ac17306be06c40ff444f84ce1a02226c1ff03b9112646e81fd1e3510e6aec951488231b2c31f415f87b6365c7f5841102be270a21bc5c9120110d63c48abe886305e4497442b86020f62148c17f0041078e14784fd052101b62b4806d052a28bc5148a25112e2e32036c42b15c6078c57b806d249110ae21584b315b910ae92484b30ebe2bd481681f8884f239c7d44425a67a0fb2211c2f90a96112434686b0845b07b40d740458e0e011411644199a8644c2000c0010c19028e00080a281170004045428b80020a2a20bc0010aa5102e000840a8223000408843a580020e9217ec00105f9006600c8514882b000433e4413800232ca208c0011e05050e0008142881f00042274069803201a2204c019081d0ace00082b280df0004037440780024f62200c0010cdd05460008150823b000408e43fb800210920ebc01903ad006e00c801a878f00041e343f7800220ea1f8c00110890f6e000893e87b300044cb43d3800222621e8c0010ff90f360008e1c879700043c843c9803211921dac0010edd0ea600091fa874700046e4439f8002297a1cdc00124010e560008704871b00646b743858002463a1bec01917590dde0008a1686df00041b7436d8002226a1b4c00112f50d9e00c85f286bb00642cc4351800250fa1a6c01909fd0c860008e5685b3006420442d58002104a0ffc00103fd0b3e0008950859b00044c342c18002263215dc00112dd0ae60008970852b00044ac4289800225d2141c001132109fe000895a84f700044c242778002260a137c00112ad098e00089b2849b00044ca4245800226c2112c0011335081600089a283f300044be41f58002263a0f5c00112b90796000895283c700044c041db800226e20e7c00112bd072e0008946837f00044b541af8002259a0d0c001136d062e000894c82e300044cc414d8002) (ReplayFast.packedGroup 6 0x448ec814f02de016ca9291a5008e02ac11181ad08861d0c0058bb68333011c20d80a7289105be01f8c8c8297139c00841038022139c047c0c702063b3421f808f0021040e0638ecd018e00448418fc5007a4304647905d0ace347c43b825b0dea19e433d825f0e42430c343888322d2498a06fc1ad10d9031e00881b9011f106c0144063855602aa008ce4f1c02389400880631c86023c9f180aa811f00440cc8e4d00c6390c6e7808f1c8e0fac0638d7f0e421c7437a919702dd023e00881991c9a373c04780c780c6390c28d8510811f0f846bf87210dea040a008cdcf1ca2023c05580110e3a465c9b48e24811f018c721804b1ca2373c063850f04064cfc0478e4d111e35fc38c85551c6638942df8567238a097c5d1934d1c89031e6e7850f00c6390c01e8687018e1c64390871d22ee1bd48cb81f522c6037c0a5416f8ace018c72183e902de040c7289229015507d634387210dea38940318e43009602ac1f48102818f018c72183eb018e391a06fce5100c6390c584906f015620041f480de82970e3c72340df888a037a081c1ad0076347a047c5550289018e7278375011e39447128dcf1c8600fc0cc8e4d1c02018c44782b52415023e6e78e2518b6390a031ce431b16373c04785a302060a5c03185331ca2017c94b80ab1c4a07d412f80231dea49842af814b091107d668291c50e6a45d43b587bd111617a473241039c9a15343a78102838734ec0a2410386c64f5ca9286d31c8d023e6c58dcf1c863804712803f0a1a023c8d1820d05de0e043de81ab022645d40558d0504ba02243f8825f0636040c117415584f203aa0a5c0671a6a0cac13681028267142c2ee86da821339ac6ec83e11cf5014e6a1805307be448a07bc29901f1035603c84dc816308d40ec409f81d6052c058801717922f0c04f84b30401027e04f80c98002020c05040b19786052c5e38ad502aa03ac05982711649027e169814b178607bc099809f178e283407b409f85a6052c5e180171792225408c4097812e0b3400b8b6b0192065c5b3809f0a9a2aca04fc2cd13ce01cc0cb8b67002e2dac35988a71156027c3b987cd16ca0fcc69184390b4e0ebc3bb803f016202bc2b9857503561b640848bb6813f0b340cb8b67002e2dac35987a5262e2d9204bc09705f6070c04f8a49032e2d9406a815109362d8a0e1ca55032e2d9c1668b190b121d8c4f3809f14920784a3d8b64833f1c043898229037a4bca04bca55032e2d9c04b8b64832f02d40e140c996ca027c2598a48816b027c5248b65016a12cc5b540b5813e29245b282cd002e29549f687a50dfa03245ad840516ba02d40aa8ab281930b3406490b8813f0b3404f80c980ea2aca04fc0930ab2027c1668b6516ce10e405680c90cce067c19d83408193024c050409f813e10140648b5c813f027c0cb80ea813f2d9404f83d125020b320e1cb65013e0b344f393170f4a1bf41148197859a02cc1388b1881ab2d9c559854d16ca0b345b383890d7e0f4455980751b6103265b2809f0ef60b3204fc2cd0d761ad452a801716d50276225926300d602742ff82790d8e03244178e1309f249f449393ff058a3dc4152809f236e0e7c1a182b8819300a40be83e32106032204ec08901d211ec3f8844b23d9005e19d808b0112027406a80790d8a120400b8025229610f42db833b03fe1b1416a87550565009603c83ce802f01e404e83cf0116027401280d52456005c19d808905b601e43628313116210a4341408b8676022c0cb41bb8b8a094a045c025013a01e404585b7079d022e19d806f05b60d4c3ac8751061601e4362808b082a1a0c32f866d0cd6070c156408b867601e436282d50902022c1d2802b103a1d543c2408b8616022c08f409d804a1944104821103020c2c0bc829102ba04d40dd81f5022624bc16a83f50139084606a81bb004a0b6c6cf815d00f21b142408534841303540dd833b004a08244df82db04e2367c1a989d713c21d7c03a95de8413194403c86c508d606041858179026a08240488d17057a1014108420980f21b140488922804b01e424185b7004907d6a388414804b0b5401281eb9c32008a0f3c075082d056603c848281ab07ac0f380730676053c06a808923bd04e609c815883d701cc19d835102ba04d40dd82f329aa276a0f3d47103770cec0cbc0e500f21b14240415d867601bc33c833102ba079c0e78a61032e29cca8a8a250f4a1f3437e87a30ee201d42a6949f01a60ebc233850d07ce00fc43b81ba832f057419d81e7039e212c1988a61108e01bc09a80790d8a19e42db8271147202cc512807501ae1be437e91af0ea21e94267868904c214a4341848304ae086c110866b10ba29bc65494ab032e04f414286da83cf51c40aec33b00de04d453881af02ba0cec09a81e70e921d640f5835283cf0cec09a81e703d70bc451741e7867611ac54b833114ca04d403c86c506a6509c3ac8a5d0ea247fc140819709022a620aec9c500e60bcc1a9875b0e1a03540ae4135867601e4362813514a21a0c3358b8709422df209ac337067601e433c81e72a2619ac24d813483cf2fec3df81ea826b04d43df8b6283b70b5407583eb2291045603a840a80f30a5c03c82d506ba1d1c1ae80790bf21b1433f866108760d9c4fe83c101d501e62fb85f9139604540ed847f0d8a3d3c03c8661099a)) (q (ReplayFast.packedGroup 6 0xb6c00a83bd00a601e419e82710b5a021e0378f69023a08241a9875f0dfe021c26387f51669021e35b95cb10aa408c25980b31479016e2db85b1002a0ef436484dd23c6154428d84cd05d9014e0298015010e016c6298e1728e21ad456b84170ef60a22043c0c904e6014e2db805305b6056202dc05b2369019606a8079153605dc31a82a2803f0e7461d801f0851016e02d8d9f0d6e2bd44eb91f503f1016e56e89cf02320a22029c0170735013e87b8e23070500562028009802a002402d80871de221742db8098801302c4aa6804f010e0d6c00483110b6216e415e885d0b6e014c032952f05860422032c00900b616dc00a8a55208a153c080405381620af400a954d010e0d6c004885d009e016c2db86231a2e2954822854f00a5013e043835b0632002604380b100b6005446185b1009e002420182bd07ad013e032805b016216dc36485b1009e021c31e86490802030c90c82bd021246a2061c01507ad0266319815680cb00542db86c90b6202c4027805b047e021c03280c324324e1c04c863d0c92033437381099b661352066c08705b6065c8228d9f047a2c7c1c382c08163016c2db801508320adc02781090492055a02dc0870162016c185835b013e0b6c00a8123019a2bac4618f3f011601d460695cb1c3202cc5984123810e0d6c04f82db1b3e0812066c08706b634fc04f405b810e0d6c16d805a81630264169808705b6027c101809f07b60b4c04382db019902661ad8087802a013c04c80b1118608d41e38087143a0fbc2d185611cbe284448983b922ee1eec3de8e590a06469a043c015009e026405888c31e7e0f1c1ca81410246100c8a481cd038a228c2dc80870e7d048e0278099143a02c204cc04f002a026476885b90b62048c9a482bd2a9a4864461840311462592091c0990051030e00a82bd2292230a04cc01507ae4d2400a80530132092c0ab4099809e005411f934900ca1d340ab406583ea383a00ac5b7119e005202bc0b52089005600a804f00ae01940d285a304f2027c1b1891305e200e45b7406580ae230c02783f510ae0a1a02bc0150a2e015c00a804f186a230c00a804f294a164c05085b900ca55342bb847680af005411a804f2432015c23183e9048606b413c849500ea06bca3881ce80af145c00ac0990d9216dc46181630c2a114c185801504f209c41fc83f5009e069c007812303ba030c0ff833b16ea46a43248056834f16dc02781a682c7058c00a85b704e2013c24381a7985e055a0b1c015118616dc1fa804f10ad05861c889f8802b230c13c809f013209c41fa82db02c20c3c000885b00de0d4c3ad874b1b3e185c00a8da516625064601416184f2027c04c82db06160f6c1698395019b0d4c3af86ff1b3e24145aa820481331344461816107f20fd40668163072202641bf846d09c6346c986416391860fd402785b7128609e416d870307d2016e04f8d9f15d6081403a805a82c309e418c414b83ce03ee14480770315033646185b707ea0b6c027885704e209e404f8d9f15d62cc410280fb1815030e26183a4817314ec931409d9e6e0c6202bcf8902ae0fa40618ead053e3b22027c06b070a020c027804900ae027405c81031da2052c770822307ce132205cc279013a015c46180cd0106013c02491d90172058c56e82710b7216dc0b0416380d609c42dc85b702c20e7c14483450c8905862c982c517460ac49959263059613ac2a381611a8e091c2fa416187f2199c7718247124d02e6035808300ae033404e816101fa295417f86c300de133c3d587610f4a1bf4138816301720a520b1c3432172287a0b0c057019a020c04e8155153a12dc292415585fe055a04ec0570106013c023809d015601ac081844304310276041820100ae03340aa809f043212b460582ff15d5015e8ec83850106013c023804910ba230c02b809d02c60d6c0b0416382f61b2400488671dc2114c42d860f0c6e15c410c409d9186164c8ec835b10ba020c0278013013a058c36480090b6e0e4cac2843b10ce01e4406416386b6015c0b0c2db00d6058402dc09f040a016c059882282c3015c04181b1040102768ec835b00ae027c461859305b601ac20180ad0012367c02dcc0b0fae081202bc85d0106013c024827c809f16dc13c91a500ae476404e81630cce016c02780cd014e45cc0b08e13124e3dc416282a50e1d05868d2805723b20274333804f014e45cca24409d813a0cc40d386a6813b469446182130b26015c2dc845300b60e5c2ca804f019a45cc8ec9551013a4812027d1a51186084c2c980a700ae16e48ec886708a6181c1ad806f02f605d442e82db22e6016c027882d0442176c31b84d1124e3dc41578161012e4f3452a4161a8b6058499d42219186469402b85b923b2084c4338453240a12ea0b0c29f203208f4293822b27aa0582109c5930659020e8ec8001010508466079184841301d408e40b59a5202d2101cd9f127107d66e383e11c0d0496500812514e106e6037830107b506c62568218814706c40514199a3b2004206fc25f04da35a412c40cf80d6052a005c14b02060dd400881990296002c081837528b602ac08d87430eda033c45780df2385046e22180aa819f02ac00891d9029e0e5c081816f0296046c0dc8c7f019e14e4276829308960a8a0dcc6f70e12088c2218305253d002e081837528b6) (q (ReplayFast.packedGroup 6 0xb9a075c0010829039e000856881cb00044e340d1800214aa066c00102a10326000881c818700041fd40bb8002412205bc0010dc902d60008e98814b00045f340a38002148a04ec001112d026e00092788133000416a409180021b3a043c001182902160008244810700041124069800229ca032c00117e5015e0008b8a80a700045f6404180022d0a01ec001034100ee0008c3e80730004501402580022fd2011c0011689007e0008022801f0004209400b800203aa004c0850c8a105c6cf816503f100060048001004900261388001001e11dc000800b001e16ec13c8474800316dc138801f06b6002c5d180090002003c26882c7057e0b6c20285b90b62010401c803b02523eac931883304e900ee5d18d170cc6154445b83250bfa3f0428d805f02c1007e13c800f00ae17fc2db85b90012101401d80c900ae0cf4138800b1746007c2d88065007a0a8c0298086807b00f401c40658d020c8c1468cdc80af09c42dc80c9003e002c00780090662015c417858f19ba078c20284550cfe0a8c01c4057803e09c4198800b1746003c098403d801e015a018c1fd0a7e401a00fc2790016007c1168189007a30d4018403d801614cc138927e8063002c00780090c8a00a441791b701e61aec199803b03122874675803d0a6616a413880a5247e3b7c8ea8030807b003c8db83330c8a1aec417800913f233ac9f1840504e2172c87782a7006100ee005801f872e31ac13880b906e21a4c020400b801e00ec23b803b003e49f42dc800b003e07642db94a504f2411401d803d0012101413880c900a60a8c1de83b301224962029c17300960ed201dc01f0052002c0ec8009080a0ef4007827905f620bc0c490f50136483429c804b01ea01a2005c00f00761914041827900de01ac00f800904e2002c41791b71d821aec20280312b2a0a243bd8ad68017007c035810306ea00241ea840500160fb201dc08300d6007c00483d50b4616dc436871f10d64b04120803b00a6040c213811b05dd014e2db801f010621ac960824123b209e400780b5105e0aa4760926727be180201ec00f00124abc94c863109da171ca45801319e1007e2db801e804b003c8b8401f801e007c0008a9e803f003c268801f04f2009200fc35b04e200f400784d105b600240298405003e00e43c680f913f23f5414f8430803f003c26882c300a609c401e8009080a007c4fc85b902fe16c426a84070dd5007e138801e80a709c4029801f801e134400484050f1a0b0c1ad81410b6216e4020887309aa007c20380c32add014e00483eb04e2014c00784d105860d6c0a082db001210142d880410b721f9c214887303360cf43318685180a101c06188610902077c2078cd501ca182405b8cce80a70d6c00784d1007a0b6c0048347080a0df428d8d17007100f600784d105b600248ec838501060e5c0c0817502d20d6c202827107e200e4433803d0bca0d1c34e82eb1162186402983bd0a360bb2029d1d902ea003c268838501060e5c004840506b609c41f8803d05b600e40c08f71124e0a7c45884c10012003c1ea85ff0cf22eec78b90590886036a01ec35b02f6186c40b88670b9a0cf406881a88073003c52a81970d7a367c55f82c100ea408a018caa115762adca0a8abe804b0c647608474801f09e4007401589b61782007c00f010606ac02985b70d9216c400a800907aa168c138832f004a026404e830f0072203ca558907007a01943248031027a0832032c211003e172a01ec00907aa168c01e850f041900e636480250b6216dc1388099013a003c04181ab00a6005400483d50b4654944428039077a01942e58943007a1c0c287820d157a41ea032c1ab05b600241ea8649010a00c403280e71c1e39fc05d8b970d3215940cb40658b4604f40328dcb157a38aa032c00907aa168c1068dc71b9a0e02018c031014644ea01cc00907aa168ca2d8039122601945084099801e020c19d81ab00a616c42db80150d9200241ea85a3294a11c423195250aa236bca2d803912260196106881a804b003c041833b00a616dc3648001043a247ca52400f84e200540329525004a014c2db85b10d920264238865d0d9211c442e8885001e203409a92d92351003e3648471001e217416d80c3038a17ec1fb830b024e02148d481970aca367c16040c38722113204cc065004a16dc2d880150d9201e42a886490b1a36bc04c40b1944608c204cd525067a0c8c04391d9072e0dc2043c00907aa168c01c891306c63f5407c881b05320e02042c07500ee03ec6cf81e480cb009402985b70b62188400483d5010a0194a52880f2956013c31e865d027a021c33c8659026a057400b8369120e126c250815b255a0a0c142803d227600e40628dfe810f16dc2d88053010a019401294a50cba0d3c364848106e5019604280250b6e16c436491d9072e21742358d350e7624040328cd3069d019609a88bb00c9021601280530b6216dc00a86c9001219242c68635294a03fc1c283990b1a01e41b9405baad2501a012c05b0b6e1b2400483ed004a021420483c5069d021604285b700a61b242d8808723c6217c3f4886a810f16dc0128086810b16dc012805b002a0214a928c4103b2021e2d8863705b6014c00a86c9067a1c941388086810b16dc4fc805b8b6e1b2400a83bd00b63afc32995410d06183c042405b80b6) (ReplayFast.packedGroup 6 0x14e00b803900a60194041833701ce006c0348434810701940738053002e00e4041826d0d422aba041c0e7023a07dc3138377052901a60fb85e306ee28d2032c06500a600e408e835b00d6040c0b792db00160f547e790e5066e006c83285ff21ce179c2f180da80cb014c01c811d25b60d6c0058e4d07aa01d41369065294a02647e78ed717460fbc04a836307d64342029c03900ca006c01c811d00a601a4171808305b609b4195810e8107039c8a883a304da1bc4551406985b607ec96d90f50e660cac7fe87ed00360a648554053811a014a032c2f90035014e01c811d25b60cdc00d85ff0275005e19a8016808301d403b8096807b0424073403ba5b647643db401780724b6c08e80170076476400487b6807706ac0a78067012643941978ed709a602ac035808f1f9e40f408b90d90fe63d9201cc6450072007c01d8549007a010419b83d303c2014c59f93971885014e25694810b122472020c1bf14861bc454e403d8072030a01dc03b008200f4059807503de035c37e87a5066e034201cc039007609b402c403980a600e413686451a52005202cd4710029014e1368015028607b413140398a92191401c826d00c900e636083571b3e19c43ad8263182e1cb403a81ba806b039c5d88644804b04846fb82ab1c1d00760fe8034802f005407e801a802b007419d8015002e073c256824c802f007400b8064803b005400e8025175d007600581ab004a00540aa83d5014a0f644a095150a9a01d43d187a508721dc437e87cd015e0ebc00e87ff293d00960aa802500ea005409f84ab0499009600f8015013a01643bd81ef004a055426787a50dfa1f3406b80ad007201a4534854d2612167c05a838900a6027a01cc059002a02740f784cf0f4a1bf406b81bd0f461c340aa800b01060c0401c847d0035020e04c8059002a02740f784cf0f4a1bf400f80d7015a05542cf86730321016600a809d003e00540aa80830a9a06e402c8db0804b005401284b3027d009600a809d0ef60dbc0aa84cf09621e9404f86fd01ae02cc092802517a62cbc1df9149071215346d8412589660052029c1910131005603280eb002a05c400b84b917e10056029806514e20cec5f88171024a05540a78e170a9a053c8ec80710022067c3ba87d3075a0ebca4f838906ea04cc6b0867b002904ce73c867b11ae514205ac5a70aea29da032c06523b202d496d814b0f6d019605a8155029e053400d806501360be40b0805311e223d4092836f00ea4f443ed8b2b179e386410d8d2b0e621cbc39686ff0fca1f2c85c81330b4d0586032814d0036055405a81ef05f207dc9f687a3282603ca099c2f90b56108c34685830b0a04cc314406597de05840328be9067612645fb416180ca1fe20a6c14d02e2020c96d815500360be40bf814d00360be40418093067604fc2ff816082ff01bc0fb41638b3e007a0aac1550c420a2407380b515ba189c00d81550bce2b620aacadd0512191400b8ae309562b6209dc1fd02c50476310811c820f46ec39c91c881f3026409d800a81a718d4ac2834b2891033e00d9169230624bc1b1829b01f1018e05488a30fd900c60188fd100c643a2060ce19013102a6151801a812f079404b82cf066e09bc05484b9039502fe1ea800a815302a419d826e8153079425582ce812f51c40c5401b80360722045d1e3052e56c200dc01b0152022c19a826d146d006e00d9471012d02a609a8337026a006c255808b066a295a045c4ad003502060fd830d030501661c480cc80af01e4240401d80ea034a00dc0810582025c00d8b7100b2007400b815514a900765c1801b80b2020470b8057157e15340408097058207b402b86c106b21d743e685ab01020b0402b8097017e01640408097157e34a4160805705ca2d4469a821b015203042c38b770ea2006c528807501162e3c685875b0ebe1cb437f825101a648b48e2871922ee0ee42538b87077e38ac273907c80370b0402b80590102025c69482e516a234d410d80a9163e161c5bb80cb0d16185416d801d23fe0a040a081d7003621d410580490d1e2d640c7831c81830b0402b809703da1d645c840a98d8216244298529049618ba040c08100ae0b0455f8337171e1acc13693d1163d020616081e1066a294202cc057157e153416080a900b2025c00f86c103da4c74060808080b30d6c02c40a9830e0b0202cc2c1032e2df402c80a90051016606780ab03360162067c06b02060dd402b8105088e00a40838abf072e153406790e7275a565a054c06b020602a40bb811a820f11ac4f68107066a05fa0cdc06700520b0496081978022061e03a8abe82ff025c0a782c1157e3854038819882cb3864007411d8a9e047207bc0f71fa901960328bf717de12ac5ed406597de0534032816502fe29d494791b117a20ec428e417f97de12b45ed416597de027c19d84b114e9058e78e82a92009049e06e932f26d60b249c28127062a0cf20b0c54b11c105767c988f7084d056e81382a51e61055e65a8f6a82a3514c150908e827b099c13291ef0c22492a09ac25f003d04c60f489e882571d0432882a2824f07cc0338186824709ac00f411d8a92039a08cc39728810006000812a822b00040f5410980020452080c001052102f600080bc80db000403640ff8002076a015c00100550086000802081f7000414540f38002)))) (q (q (ReplayFast.packedGroup 6 0x144293807b055e1ba47b384cb1e7501560148deb05563972018c029003620040fe80ab00620aac0968edb00be00a402a90c5025e4b6c020880928a5015601481a328a60eac6ab850921cd0126318807911dd00d601f82810dd255a443d8ac925ba2be2014c0290092016400d806b006a4f8c0ba80c70aaa11ca01ac02900b20154014801b00d6031c99e81fc8053016407480090052016402b8745006a190c03c800d0e8a0164064837b00ae05a40bd806b027a059403340358052139c01a801b00b2015c4588745001a0dec1cb853d0dd22a6c43d82368053002402b8059006a139c03884dd01aa00a4036807300360a9414c8f4a80e7049c197827280e3137400d819501a61042036c059006a0384273949d024500d600480bf00b20604273807104da00d4036407180da01640be816b0302006c035842d003e0054132947100e207f416e83270b1901b6260805728b644fc390876b0dea01640c0927d00da01f408c807280fb11ac03c916926aa060400d8299054a04641a4806e80e7006c02b806b020602ac8e1829f02263b1c437905480df0c5c7b2406d803601ac05481fd0062182c0818d570f3d019e037806c80b300fc02bc05900ce00a4033805900ae47640bb806b00e3040c00a811b01e6365c075406780ae00e202cc05900ae4764004801f06f650ac43380618196026202cc05923b205ec0c081752586002202cc01b00b247640c081751161016602b831100f2128c02c805786b60e5c00d91d900ae150411e824701d202ac155829f00ce01841f2902a80c34764033839700c24ddc8f7406784da01a2030d1d904da0ac202bc397070a006c8ec81fb00c20b6418f81cd060e50ac033823900ad019e082803280c3006c03380ab05560a7c0389093052e0182038c39709ce439c195936a80cf0e5c00d91d904720a6415281fd052e0d847988f4d085a115c1b84057853211cc14b901a80ab02f4004405386a63fa407d403f8012014c073803f161e1afc02a403f807e01c4039806700ae014c07386b300aa28bc03e82db0612006c5658137065605b45c28ad30e161d440c9407d81ce1acc02a807100ae0cac136803f00ce28bc00d810d00e60664170802317be02cc09c8b0480ab01c402b803f00aa461a038c06700a60ea2033c33500af039c00a803f0d82015c1cd80730261015e01f801505e6006a02ac0b304da008a029c337067600fc00d801505e6039c3608321288a1d7c3d3805306323f5c36280572271014e19b803f00360054179833b00a628bc086803280a700fc00d8337002a0bcc19d80e700a60434464829480a70cdc19d803f003600541798054807f00fc4eb833713ba014c25989ba80a70cd401fc01528e2275a01cc01505e2006a003c335000e09b401a803900fe0d7c8ec802128b60b14441886b007e0d9413680350e3e008c00d8335258209040e3810b02260754106821f0a9a056c7d04035a65601a48ec400786560cdc365826d06be52941bc84bb006a35dc034800680730d6c43640238046014a019c029002e02aa011c039003e002419b80331682008c35f89e300ce01c40cc8309276a2c8a038c01f066e00cc04289e2806701c400f89e1066a00ca038c01f00fa01c4041808585ee006a041c35b033101f600f8277066e09ec19a84b304fd01d678e8f31047637d201cc01f06b601d414b801f03f601a401c8017015201f4451832b0fd901f619583ca807301d4273801f00d2006c03a8297003207ec0c491ab23ae0024365808b030a1aac01c407580ea01f4004801f00a61b2c8f18cdd10d501fe213815d048e08e4807407d8036007c19b833500a6005c00486cb123a01f408980b1048101f652284ab148101d600f8069828201a445282d119ca0e5c03a80b908b101d619581b280d3005c39982d1066a085a033c27b00e2278a029caaf003e247419a84ad143d006614b92db00a6019c5ea933f01524adc0c4801902a601a419c8ec103a6052462a809918da100a034c6e910c227dc01440678176019607f800e80bf1124014401980a6146414b801880a714648b08d61267e1d0405484ed0a5a014c191857f25b5014e29786a300fd00661ad92db0a86006201ac099294a0efc79f4017802e03e401a4017806a012c04c83fd002e115442c4035806a022401a80530b4a4be4078841e80a700d48ec81ab00a6017c6b08fd51226178442b8a110cf601f440d405f80a600d48ec801b00be028c89e803880bf00d48ec8053239a006a029c03523b2006c14b91d11cc600ea01ac035003605e40bb805300be00ec07a91cd01ba4dac19185ff065616340b1809880bf05cc0b3817900ce14cc004805f0c961fc4a8f80ef0be1014e0bb81790036014c01d82970071014e0bc816700a60cac02cc0c1003d014e0f892e4807b0ff4a144039828a041c1d3803908e6054201dc0f706c500e60ce8db5053a3eda01ac02b0011005e03381731025002696d8039023a00d48ec87b7001200d400b8039023a00f4020826d079a044403981f92bae0aea004c0350072047402c8303001200ea01ac03900a6005401a82ff1b3e00e4029801700de007c01a801505fe4f2c03289170109019600a806f05fe4f2c3af86ff0136047403a88c10fae1e3c056821b1c3209ac04388fd150d00d60298015002e01bc01c803505ea006a01ac0352795) (ReplayFast.packedGroup 5 0xc62005c00501120014000803f005a38346f0854d01c900160008009019200144928fd508d631a2002c00100120c2c06480250062172a000c00b001a006c00280010a820a5c00f801700390006014801b000203e401d400d800a006400d80290012003401f802d000e00441788014801b006400d8001005200840158159014207041af82a3041e10dc0134005800a4b6c6b088d70032003c1ad8001003622c4006853118d200f402d845d09860114044400d800200a41db4005801e00cc634800d07aa002400280f8808b00048ff8030800b011448191850b4a0012022c02b2ad200160248004806b01e40db40338052003403289f880632e6c060402d808200fa006c00f07aa005c00286490011001600d825f06b6000401486e7152a013478684c50492085400295590ace00fc00687190cf245d406f401f80020a8c14b806e803b147c000c02d003e006c000835b003a0cd4136832b01c601a4972401f803e00b62e68001004f36bc03c92ae803f007c01380010dd20c44187942b16f20084247802d2a260d3a012c31102020c3a00fc01b0002031400e400381e6057c0754001800200941ad801f006250ac4818061000500c6012802786b6007c15f80c0804b000400b80f5005200941b0832b04da0cd49b78d3b25ca15b403484ed09ca02dc01f84210466223a012c001004e1cac3028017020a051c0124027803e00540008017003603d4082803104ca099c22782c90d26130c0138a6d04e60bc40194027802a006c07e80910c9a009a018c01f1c3200c414b92db17aa201a018c539005227e2012c01b005230e41538032800300d41ad80010c46059404c4001806a0d6c00f802500622de40008660806300d401288d7006200a415f830b0ba600fa01ac025052e00a40188189186a00fa018c02501ba4f3c0128741003603e4014833e804b00c41ad80450036013c96d8d61003e00d412f811f004a08ec020807706162de437484971e5d00960148025208e1f3c3b291751a0a37941558e30809f00a402c91b3009e29e44858c3907ce4a5c02883ab1f0d01460148c39252e37ca027c059005201441d580bf00a6470c03a82ab009d014e91c8ace80a300a405f8e8100a2470c027823d252e378a028d2391be10116018804506b6006c02a82490476007c0ab83dd00a101160188045006b0d6c16d92db007e0054185809300a64c9401a4051a06e0aac79440458062006c0ab8029008a063489f871922ae015402c91b300ae0aac773903700a201ec15786e921f60dac076820720e1015e00d80592366055c0148045031a44fc38c8055127606d402b8f2880b300a41944057a2ae)) (q (ReplayFast.packedGroup 4 0x3400c829700010036014801c801700140048003031200ac07c8012800b0024001800f002e11ac0be802100160cdc19a81c7000a0a5c00382728017005409a80250132009ca38800b0afa0032007c0090006022c008800f008e00ac27380a7003d004606c81fb0d9601740108043003d003e273813500060384004949d001e04a407c801e80030f0c000400d802203aa001c02f00060d6c01f8135002a150416d836d06a61d6c396800d0436008a017c003052e028c96d8d6100360c2c017839703a20a4c458402f80060a5c96d830b06b6024c09a80a31ac200c4017802280630064185801b116200dc00940238182008a016c25f00d100a607f8022804f0334011402598d2008a000c0011b69007e0008926803b00047ea401380023b7a008c00123c9003e1358022801b0004127400b8196008a002c001085e02a2001c01b00060004004837b10ba476405e892717361d140648175022a31a469b9569006a138427686e90c0622c2001c35b0002003400786490036005c005800505b611bc001832f19fe005c3f984512351003e005800d000a006c00089250b96003c440939d27c2012c2d290dd09c20e341d0400f8002172c492833b083a320c00786430a364a648b48cc90092004c1e483a0801f00042e584ef116246cc091400d800a) (q (ReplayFast.packedGroup 1 0x70c4004005800200fc001804100720662000c0050012006c001800b002e11ac4518001026a00b419b832b010207ec3f6802100c604ac0674001804a) (ReplayFast.packedGroup 0 0x2400280030036000401f91d9000e0cac14b80a30082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33712 : (runProg 6 (evenMask 217) (s33712,get4 s33712 0) p33712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h84 h86 h88 h90 h94 h100 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33712 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3980,(R (R Z7286 u44 44) u82 82),(R u1 Z4 1)⟩,⟨Z811,(R Z5008 u112 112),Z811,Z811⟩,⟨Z2015,(R Z5801 u106 106),Z2015,Z2015⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6752 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4234 u84 84),(R Z7467 u85 85),(R Z189 u100 100)⟩,⟨Z1235,(R Z5161 u112 112),Z1235,Z1235⟩,⟨(R u46 Z2304 46),(R Z6038 u70 70),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u94 Z3216 94),Z6882,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4593 u106 106),(R Z7762 u44 44),(R u65 Z452 65)⟩,⟨Z1413,(R (R Z5296 u84 84) u106 106),Z1413,Z1413⟩,⟨Z2541,(R Z6234 u85 85),Z2541,Z2541⟩,⟨Z3399,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z611,(R Z4783 u84 84),Z611,Z611⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5570 u90 90) u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2806,(R Z6562 u118 118),Z2806,Z2806⟩,⟨Z3680,Z7160,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4040,Z7333,(R u65 Z26 65)⟩,⟨Z924,(R (R Z5059 u84 84) u90 90),Z924,Z924⟩,⟨Z2107,(R Z5842 u106 106),Z2107,Z2107⟩,⟨Z3071,(R Z6777 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z268 u22 22),(R Z4371 u90 90),(R Z7600 u44 44),(R Z268 u22 22)⟩,⟨Z1297,(R (R Z5208 u84 84) u90 90),Z1297,Z1297⟩,⟨(R u46 Z2355 46),(R Z6090 u70 70),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u127 Z3255 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z485,(R Z4664 u106 106),(R (R Z7810 u44 44) u118 118),Z485⟩,⟨(R u94 Z1479 94),(R Z5428 u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2595 49),Z6290,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,(R Z7052 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z656 79),(R Z4869 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1815 u100 100),(R Z5621 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2855,(R Z6622 u118 118),Z2855,Z2855⟩,⟨Z3758,(R Z7185 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4134 u90 90),(R Z7372 u44 44),(R u1 Z43 1)⟩,⟨Z979,(R Z5098 u112 112),Z979,Z979⟩,⟨(R u46 Z2153 46),(R Z5870 u112 112),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3109,Z6817,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z335 79),Z4422,(R Z7650 u118 118),(R u79 Z335 79)⟩,⟨Z1370,(R (R Z5232 u84 84) u90 90),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6136,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z6937 u70 70) u85 85),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4720 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5505 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,Z6402,Z2647,Z2647⟩,⟨Z3559,(R Z7081 u85 85),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z742 79),Z4912,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1900,(R Z5718 u106 106),Z1900,Z1900⟩,⟨(R u49 Z2927 49),Z6708,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3814,(R (R Z7225 u82 82) u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4184,(R Z7428 u85 85),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),Z5127,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2236,Z5984,Z2236,Z2236⟩,⟨(R u63 Z3127 63),(R Z6851 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4512,(R (R Z7680 u44 44) u118 118),(R u88 Z396 88)⟩,⟨Z1397,(R Z5266 u84 84),Z1397,Z1397⟩,⟨(R u113 Z2525 113),(R Z6184 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R (R Z6996 u44 44) u70 70),Z3325,Z3325⟩⟩,⟨⟨(R Z591 u44 44),Z4759,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5536 u90 90),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6472,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3619,Z7117,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z760 15),(R Z4962 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1934,(R Z5739 u112 112),Z1934,Z1934⟩,⟨Z2977,(R Z6731 u82 82),Z2977,Z2977⟩,⟨Z3860,(R Z7256 u82 82),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3994 u90 90),(R Z7294 u85 85),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5022 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2066 104),(R Z5811 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3024 63),(R Z6758 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4244 u84 84),(R Z7487 u85 85),(R (R Z193 u84 84) u100 100)⟩,⟨Z1254,(R Z5172 u106 106),Z1254,Z1254⟩,⟨Z2341,(R Z6052 u70 70),Z2341,Z2341⟩,⟨(R u63 Z3234 63),(R Z6888 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z463,Z4614,(R Z7771 u44 44),Z463⟩,⟨Z1427,(R Z5305 u84 84),Z1427,Z1427⟩,⟨(R u49 Z2545 49),Z6246,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R (R Z7036 u70 70) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z615,(R (R Z4819 u90 90) u106 106),Z615,Z615⟩,⟨Z1765,(R Z5580 u90 90),Z1765,Z1765⟩,⟨(R u63 Z2815 63),Z6578,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3688,(R (R Z7165 u44 44) u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4064,(R Z7341 u118 118),(R u65 Z30 65)⟩,⟨Z940,(R Z5065 u84 84),Z940,Z940⟩,⟨Z2128,(R Z5846 u106 106),Z2128,Z2128⟩,⟨Z3093,(R Z6784 u85 85),Z3093,Z3093⟩⟩,⟨⟨(R Z272 u22 22),(R Z4378 u90 90),Z7622,(R Z272 u22 22)⟩,⟨Z1304,(R Z5214 u84 84),Z1304,Z1304⟩,⟨(R u46 Z2359 46),(R Z6100 u70 70),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u127 Z3259 127),(R (R Z6909 u70 70) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4684,(R Z7836 u44 44),(R Z507 u106 106)⟩,⟨(R Z1499 u85 85),Z5459,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2609 49),(R Z6304 u85 85),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3505,Z7058,Z3505,Z3505⟩⟩,⟨⟨Z669,(R Z4886 u106 106),Z669,Z669⟩,⟨(R u36 Z1828 36),(R Z5635 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6664,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3763,(R (R Z7190 u82 82) u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4146,Z7387,(R u65 Z65 65)⟩,⟨Z986,(R Z5104 u90 90),Z986,Z986⟩,⟨Z2189,Z5918,Z2189,Z2189⟩,⟨Z3113,Z6823,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z344 79),Z4450,Z7657,(R u79 Z344 79)⟩,⟨Z1381,(R (R Z5240 u84 84) u106 106),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6150 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R (R Z6966 u44 44) u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4734 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5509 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2664 36),Z6418,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3572,Z7101,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z746 79),(R Z4922 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1912,Z5724,Z1912,Z1912⟩,⟨(R u113 Z2943 113),(R Z6715 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3826,(R Z7230 u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4199 u84 84) u90 90),(R Z7444 u85 85),Z139⟩,⟨(R u88 Z1165 88),Z5140,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2241,Z5996,Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z6857,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,(R Z4526 u106 106),(R Z7687 u118 118),Z406⟩,⟨Z1401,(R Z5280 u84 84),Z1401,Z1401⟩,⟨(R u113 Z2529 113),(R Z6198 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R (R Z7004 u44 44) u70 70),Z3352,Z3352⟩⟩,⟨⟨Z599,Z4765,Z599,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5540 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6484,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,(R Z7132 u44 44),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z764 15),(R Z4970 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u46 Z1944 46),Z5745,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨Z2984,Z6736,Z2984,Z2984⟩,⟨Z3866,(R (R Z7263 u82 82) u118 118),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4006,(R Z7306 u85 85),(R u1 Z18 1)⟩,⟨Z879,(R Z5037 u106 106),Z879,Z879⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5818 u106 106),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u127 Z3049 127),(R Z6763 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4340,(R Z7573 u44 44),(R u1 Z201 1)⟩,⟨(R Z1283 u90 90),(R Z5176 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2345 u110 110),(R Z6064 u70 70),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3247 63),(R Z6893 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z475,Z4640,(R Z7790 u44 44),Z475⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5310 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2549 49),Z6260,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,(R Z7041 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z620 15),(R Z4845 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u36 Z1774 36),(R Z5586 u90 90),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u127 Z2837 127),(R Z6594 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3704,(R Z7172 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z35,Z4092,Z7356,Z35⟩,⟨(R Z965 u84 84),(R Z5070 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2134 u106 106),(R Z5850 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3097 u44 44),(R Z6792 u85 85),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4393 u90 90) u106 106),(R Z7630 u118 118),(R u15 Z305 15)⟩,⟨Z1343,(R (R Z5222 u84 84) u90 90),Z1343,Z1343⟩,⟨(R u46 Z2363 46),Z6108,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u63 Z3265 63),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4700,(R (R Z7846 u44 44) u118 118),(R (R Z511 u90 90) u106 106)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5477 u112 112),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2623 113),(R Z6318 u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3514,Z7065,Z3514,Z3514⟩⟩,⟨⟨(R u94 Z709 94),(R Z4898 u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1871,(R Z5647 u112 112),Z1871,Z1871⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6680 u44 44),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3771,(R (R Z7201 u82 82) u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4162 u106 106),Z7396,(R u1 Z91 1)⟩,⟨(R Z993 u24 24),(R (R Z5111 u90 90) u112 112),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2217,(R Z5962 u82 82),Z2217,Z2217⟩,⟨Z3117,Z6828,Z3117,Z3117⟩⟩,⟨⟨Z364,Z4460,Z7664,Z364⟩,⟨Z1388,(R Z5247 u84 84),Z1388,Z1388⟩,⟨(R u49 Z2509 49),(R Z6162 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z6974 u70 70),Z3317,Z3317⟩⟩,⟨⟨Z567,(R Z4744 u106 106),Z567,Z567⟩,⟨Z1606,(R (R Z5517 u90 90) u112 112),Z1606,Z1606⟩,⟨Z2669,Z6440,Z2669,Z2669⟩,⟨Z3589,Z7106,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z750 79),(R Z4928 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1922,Z5730,Z1922,Z1922⟩,⟨(R u113 Z2953 113),(R Z6721 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3831,(R (R Z7236 u82 82) u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z158,(R Z4206 u84 84),(R Z7452 u85 85),Z158⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5144 u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6020,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3163 127),Z6862,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4537 u112 112),(R Z7743 u44 44),(R u65 Z434 65)⟩,⟨Z1405,(R Z5284 u84 84),Z1405,Z1405⟩,⟨(R u113 Z2533 113),(R Z6212 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,(R (R Z7011 u44 44) u70 70),Z3375,Z3375⟩⟩,⟨⟨Z603,(R (R Z4770 u84 84) u90 90),Z603,Z603⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5555 u90 90) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2755,Z6534,Z2755,Z2755⟩,⟨Z3654,(R Z7140 u44 44),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z768 15),(R Z4977 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2001 u40 40),(R Z5749 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2989,Z6742,Z2989,Z2989⟩,⟨Z3881,(R Z7269 u82 82),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4024 u106 106),(R Z7327 u44 44),(R u65 Z22 65)⟩,⟨(R Z889 u22 22),(R Z5047 u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2084,(R Z5834 u112 112),Z2084,Z2084⟩,⟨(R u127 Z3057 127),Z6770,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4356 u112 112),(R Z7592 u44 44),(R u65 Z238 65)⟩,⟨Z1290,(R Z5183 u112 112),Z1290,Z1290⟩,⟨(R u46 Z2351 46),(R Z6078 u70 70),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u127 Z3251 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z481,(R Z4656 u106 106),Z7805,Z481⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5420 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2570 113),(R Z6276 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,(R Z7047 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z645 79),(R Z4855 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1809,(R Z5604 u112 112),Z1809,Z1809⟩,⟨(R u127 Z2847 127),Z6606,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3721,(R Z7178 u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4108 u112 112),(R Z7365 u44 44),(R u1 Z39 1)⟩,⟨Z972,Z5091,Z972,Z972⟩,⟨(R u46 Z2143 46),(R Z5857 u112 112),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3105,Z6812,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z320 15),(R Z4402 u90 90),Z7644,(R u15 Z320 15)⟩,⟨Z1362,(R (R (R Z5228 u84 84) u90 90) u106 106),Z1362,Z1362⟩,⟨(R u46 Z2367 46),Z6124,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u63 Z3269 63),(R Z6922 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4712 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1542 94),(R Z5491 u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2634 113),(R Z6338 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,(R Z7070 u85 85),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z731 15),Z4903,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1894,(R Z5688 u106 106),Z1894,Z1894⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6688 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3795,(R Z7219 u82 82),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4174 u112 112),(R (R Z7418 u44 44) u85 85),(R u65 Z116 65)⟩,⟨(R Z1045 u22 22),Z5116,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2224,(R Z5970 u85 85),Z2224,Z2224⟩,⟨Z3121,Z6845,Z3121,Z3121⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4486 u106 106),Z7675,(R (R Z379 u24 24) u40 40)⟩,⟨Z1393,(R (R Z5261 u84 84) u106 106),Z1393,Z1393⟩,⟨(R u49 Z2515 49),(R Z6172 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3321,(R (R Z6980 u70 70) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R Z587 u44 44),(R Z4751 u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5528 u90 90) u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2695 u84 84),Z6456,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3614,Z7112,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z754 79),(R Z4934 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1930,(R Z5735 u106 106),Z1930,Z1930⟩,⟨Z2961,(R (R Z6726 u44 44) u70 70),Z2961,Z2961⟩,⟨Z3848,(R Z7251 u82 82),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4226 u84 84) u106 106),(R Z7462 u85 85),Z162⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5157,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2295,(R Z6030 u70 70),Z2295,Z2295⟩,⟨Z3177,(R Z6875 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),Z4542,Z7756,(R u65 Z446 65)⟩,⟨Z1409,(R (R Z5292 u84 84) u106 106),Z1409,Z1409⟩,⟨(R u113 Z2537 113),(R Z6224 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R Z7024 u70 70),Z3392,Z3392⟩⟩,⟨⟨Z607,(R (R Z4777 u84 84) u106 106),Z607,Z607⟩,⟨(R u36 Z1726 36),(R Z5563 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2776 u22 22),Z6548,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3665,Z7146,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z789 79),Z4989,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2007 104),(R Z5796 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3002,Z6747,Z3002,Z3002⟩,⟨(R Z3907 u84 84),(R (R Z7281 u82 82) u118 118),(R Z3907 u84 84),(R Z3907 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3982 u84 84),(R (R Z7290 u82 82) u118 118),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5009,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R Z5803 u112 112),Z2029,Z2029⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6754 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4236 u84 84),(R (R Z7480 u44 44) u85 85),(R (R Z190 u84 84) u100 100)⟩,⟨Z1236,Z5162,Z1236,Z1236⟩,⟨Z2338,(R Z6040 u70 70),Z2338,Z2338⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6883 u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z455,(R Z4596 u106 106),(R Z7766 u118 118),Z455⟩,⟨Z1414,(R (R Z5297 u84 84) u106 106),Z1414,Z1414⟩,⟨(R u49 Z2542 49),(R Z6236 u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,(R (R Z7030 u44 44) u70 70),Z3412,Z3412⟩⟩,⟨⟨Z612,(R Z4809 u112 112),Z612,Z612⟩,⟨(R Z1761 u100 100),(R (R Z5571 u90 90) u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2808 63),Z6566,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3683,(R Z7161 u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4046,Z7334,(R u65 Z27 65)⟩,⟨Z926,(R Z5060 u84 84),Z926,Z926⟩,⟨Z2108,(R (R Z5843 u106 106) u112 112),Z2108,Z2108⟩,⟨Z3082,Z6778,Z3082,Z3082⟩⟩,⟨⟨Z269,(R Z4374 u90 90),Z7602,Z269⟩,⟨Z1298,(R Z5209 u84 84),Z1298,Z1298⟩,⟨(R u46 Z2356 46),(R Z6092 u70 70),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u127 Z3256 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z486,(R Z4668 u106 106),(R Z7815 u118 118),Z486⟩,⟨(R u94 Z1480 94),Z5442,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2596 49),Z6292,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,(R Z7053 u85 85),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z657 79),(R Z4872 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,Z5623,Z1817,Z1817⟩,⟨Z2859,Z6626,Z2859,Z2859⟩,⟨Z3760,(R (R Z7186 u82 82) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4138,Z7374,(R u1 Z44 1)⟩,⟨Z980,Z5100,Z980,Z980⟩,⟨(R u46 Z2154 46),(R Z5871 u112 112),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3110,Z6819,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z340 79),Z4426,Z7651,(R u79 Z340 79)⟩,⟨Z1371,(R (R Z5234 u84 84) u90 90),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6138,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z6938 u70 70) u85 85),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4724,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5506,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2655 36),Z6410,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3560,Z7095,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z743 79),(R Z4914 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1901,(R Z5721 u112 112),Z1901,Z1901⟩,⟨(R u49 Z2929 49),(R Z6710 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3816,(R Z7226 u82 82),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4188,(R (R Z7429 u44 44) u85 85),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z5131 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2237,Z5990,Z2237,Z2237⟩,⟨(R u63 Z3128 63),Z6853,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 Z397 104),Z4518,(R Z7681 u44 44),(R u104 Z397 104)⟩,⟨Z1398,(R Z5267 u84 84),Z1398,Z1398⟩,⟨(R u113 Z2526 113),(R Z6186 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R Z6998 u70 70),Z3326,Z3326⟩⟩,⟨⟨Z593,(R Z4761 u106 106),Z593,Z593⟩,⟨Z1659,(R Z5537 u90 90),Z1659,Z1659⟩,⟨Z2700,(R Z6474 u44 44),Z2700,Z2700⟩,⟨Z3620,Z7128,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z761 15),Z4965,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u46 Z1941 46),Z5742,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨Z2978,Z6732,Z2978,Z2978⟩,⟨Z3861,(R Z7257 u82 82),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3996 u90 90),(R Z7295 u85 85),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5025 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2072 104),(R Z5812 u112 112),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u63 Z3025 63),(R (R Z6759 u44 44) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z194,(R Z4250 u84 84),(R (R Z7488 u85 85) u118 118),Z194⟩,⟨Z1259,(R Z5173 u106 106),Z1259,Z1259⟩,⟨(R Z2342 u110 110),(R Z6054 u70 70),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3238 63),(R Z6889 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z469,(R Z4624 u106 106),Z7784,Z469⟩,⟨Z1430,(R (R Z5307 u84 84) u112 112),Z1430,Z1430⟩,⟨(R u49 Z2546 49),Z6248,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,(R Z7037 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z616,(R Z4821 u90 90),Z616,Z616⟩,⟨(R u36 Z1770 36),(R (R Z5581 u90 90) u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2824 63),Z6580,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3697,(R Z7166 u44 44),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4066 u90 90),Z7342,(R u65 Z31 65)⟩,⟨Z941,(R (R Z5066 u84 84) u106 106),Z941,Z941⟩,⟨(R Z2130 u106 106),(R (R Z5847 u106 106) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3094 u44 44),(R Z6785 u85 85),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4379 u90 90),(R Z7624 u44 44),(R Z273 u22 22)⟩,⟨Z1308,(R (R Z5215 u84 84) u106 106),Z1308,Z1308⟩,⟨(R u46 Z2360 46),(R Z6102 u82 82),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u127 Z3261 127),(R (R Z6911 u70 70) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4690,(R Z7840 u118 118),(R (R Z508 u90 90) u106 106)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5460 u112 112),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2610 49),(R Z6310 u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3506,Z7060,Z3506,Z3506⟩⟩,⟨⟨Z671,(R Z4888 u106 106),Z671,Z671⟩,⟨(R u36 Z1834 36),(R Z5636 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6666 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3764,(R (R Z7193 u82 82) u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4147,(R Z7389 u44 44),(R u65 Z70 65)⟩,⟨Z990,(R Z5106 u90 90),Z990,Z990⟩,⟨(R Z2211 u44 44),(R Z5954 u70 70),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3114,(R Z6824 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z346 79),(R Z4454 u112 112),(R Z7658 u118 118),(R u79 Z346 79)⟩,⟨Z1382,(R (R Z5243 u84 84) u112 112),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6152 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),(R Z6970 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4737 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5510 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2665,(R Z6430 u44 44),Z2665,Z2665⟩,⟨Z3575,(R Z7102 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4923 u84 84) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1918,(R Z5725 u106 106),Z1918,Z1918⟩,⟨(R u113 Z2946 113),(R (R Z6716 u70 70) u85 85),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3828,(R Z7232 u82 82),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4200 u84 84) u90 90),(R Z7445 u85 85),Z141⟩,⟨(R Z1181 u85 85),(R Z5141 u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2278,Z6008,Z2278,Z2278⟩,⟨(R u127 Z3153 127),(R Z6858 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4528 u106 106),(R Z7736 u44 44),(R u1 Z414 1)⟩,⟨Z1402,(R (R Z5281 u84 84) u112 112),Z1402,Z1402⟩,⟨(R u113 Z2530 113),(R Z6200 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R Z7006 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z600,Z4766,Z600,Z600⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5541 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6486 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,Z7134,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4972 u90 90) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1951 104),Z5746,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2986,Z6738,Z2986,Z2986⟩,⟨Z3868,(R Z7264 u82 82),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4014,Z7320,(R u65 Z19 65)⟩,⟨(R Z885 u22 22),(R (R Z5038 u106 106) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R Z5819 u106 106) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u127 Z3050 127),(R Z6764 u85 85),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4342 u106 106),Z7575,(R u1 Z211 1)⟩,⟨(R Z1285 u90 90),(R Z5177 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2347,(R Z6066 u70 70),Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z6895 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z478,Z4646,(R Z7794 u118 118),Z478⟩,⟨(R Z1443 u90 90),(R Z5311 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2550 49),Z6270,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3439,(R Z7043 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z621 15),Z4850,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1782,Z5599,Z1782,Z1782⟩,⟨(R u127 Z2840 127),(R Z6596 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3706,(R (R Z7173 u82 82) u85 85),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4098,(R Z7357 u44 44),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z5071 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2135,(R Z5851 u106 106),Z2135,Z2135⟩,⟨Z3099,Z6806,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4394 u90 90) u106 106),Z7631,(R u15 Z308 15)⟩,⟨Z1344,(R (R Z5224 u84 84) u90 90),Z1344,Z1344⟩,⟨(R u46 Z2364 46),(R Z6112 u85 85),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u63 Z3266 63),(R (R Z6916 u70 70) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z512,Z4704,(R Z7847 u44 44),Z512⟩,⟨(R u94 Z1536 94),(R Z5484 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2624 113),(R Z6328 u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R Z7066 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4899 u112 112),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1873,(R Z5648 u112 112),Z1873,Z1873⟩,⟨(R u104 Z2902 104),(R (R Z6682 u44 44) u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3773,(R Z7215 u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4164 u106 106),(R Z7397 u118 118),(R u1 Z92 1)⟩,⟨(R Z995 u24 24),(R Z5112 u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2218,(R Z5964 u82 82),Z2218,Z2218⟩,⟨Z3118,Z6840,Z3118,Z3118⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4462,(R Z7665 u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1389,(R (R Z5254 u84 84) u112 112),Z1389,Z1389⟩,⟨(R u49 Z2510 49),(R Z6164 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R Z6976 u70 70),Z3318,Z3318⟩⟩,⟨⟨Z576,(R Z4747 u112 112),Z576,Z576⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5518 u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2678,(R Z6442 u118 118),Z2678,Z2678⟩,⟨Z3593,Z7108,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z751 79),(R Z4929 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,Z5731,Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R Z6722 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3832,(R Z7237 u82 82),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4210 u84 84),(R Z7453 u85 85),(R u36 Z159 36)⟩,⟨(R u88 Z1217 88),Z5145,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z6022 u118 118),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u127 Z3164 127),Z6871,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4538 u112 112),(R Z7746 u118 118),(R u65 Z437 65)⟩,⟨Z1406,(R (R Z5285 u84 84) u106 106),Z1406,Z1406⟩,⟨(R u113 Z2534 113),(R (R Z6214 u44 44) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3376,(R Z7013 u70 70),Z3376,Z3376⟩⟩,⟨⟨Z604,(R Z4771 u84 84),Z604,Z604⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5556 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2764,Z6536,Z2764,Z2764⟩,⟨Z3656,Z7142,Z3656,Z3656⟩⟩,⟨⟨(R u79 Z785 79),(R Z4978 u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2002 u40 40),Z5750,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2990,(R Z6743 u44 44),Z2990,Z2990⟩,⟨Z3883,(R (R Z7270 u82 82) u118 118),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,Z7329,(R u65 Z23 65)⟩,⟨Z917,(R Z5051 u112 112),Z917,Z917⟩,⟨Z2096,(R Z5838 u106 106),Z2096,Z2096⟩,⟨(R u127 Z3061 127),Z6773,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4360,Z7594,(R (R Z244 u70 70) u85 85)⟩,⟨Z1291,Z5186,Z1291,Z1291⟩,⟨(R u46 Z2352 46),(R Z6080 u70 70),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u127 Z3252 127),(R Z6900 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z482,(R (R Z4658 u106 106) u112 112),(R Z7806 u118 118),Z482⟩,⟨Z1447,(R Z5423 u90 90),Z1447,Z1447⟩,⟨(R u113 Z2575 113),Z6282,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,(R (R Z7048 u44 44) u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z646 79),Z4856,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1812 u100 100),Z5606,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2849 127),Z6608,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3722,(R Z7179 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4112,Z7367,(R u1 Z40 1)⟩,⟨Z973,Z5093,Z973,Z973⟩,⟨Z2144,(R Z5859 u112 112),Z2144,Z2144⟩,⟨Z3106,(R Z6813 u44 44),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4406 u90 90) u112 112),Z7646,(R u79 Z328 79)⟩,⟨Z1364,(R (R Z5229 u84 84) u90 90),Z1364,Z1364⟩,⟨(R u46 Z2368 46),Z6130,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u63 Z3270 63),(R (R Z6927 u44 44) u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4714 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5493 u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2635 113),(R Z6340 u85 85),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3539,(R Z7072 u85 85),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z732 15),(R Z4904 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1896,(R (R Z5689 u106 106) u112 112),Z1896,Z1896⟩,⟨Z2912,(R Z6702 u118 118),Z2912,Z2912⟩,⟨Z3800,(R Z7221 u82 82),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4176 u112 112),(R Z7422 u85 85),(R u65 Z117 65)⟩,⟨(R Z1046 u22 22),(R Z5120 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2229,(R Z5972 u85 85),Z2229,Z2229⟩,⟨Z3122,(R Z6846 u118 118),Z3122,Z3122⟩⟩,⟨⟨(R u88 Z385 88),(R Z4488 u106 106),(R Z7676 u118 118),(R u88 Z385 88)⟩,⟨Z1394,(R Z5262 u84 84),Z1394,Z1394⟩,⟨(R u49 Z2518 49),(R (R Z6174 u82 82) u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3322,(R Z6981 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R Z588 u44 44),Z4753,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5533 u90 90),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6458,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3616,(R Z7113 u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z755 79),(R Z4935 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1931,(R Z5736 u106 106),Z1931,Z1931⟩,⟨Z2965,(R Z6728 u70 70),Z2965,Z2965⟩,⟨Z3849,(R (R Z7252 u44 44) u82 82),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4228 u84 84) u106 106),(R (R Z7463 u44 44) u85 85),Z172⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5158 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u46 Z2300 46),(R Z6032 u70 70),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u46 Z3194 46),(R (R Z6876 u44 44) u118 118),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u65 Z447 65),Z4546,Z7758,(R u65 Z447 65)⟩,⟨Z1410,(R (R Z5293 u84 84) u106 106),Z1410,Z1410⟩,⟨(R u113 Z2538 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3394,(R (R Z7025 u70 70) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z608,(R Z4779 u84 84),Z608,Z608⟩,⟨Z1737,(R (R Z5567 u90 90) u106 106),Z1737,Z1737⟩,⟨(R Z2777 u22 22),(R Z6552 u44 44),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3666,(R Z7150 u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z790 79),Z5003,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z2009 104),(R Z5797 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3012 u106 106),(R Z6748 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨(R Z3919 u90 90),(R Z7282 u82 82),(R Z3919 u90 90),(R Z3919 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3984 u84 84),(R Z7291 u82 82),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5010,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2059 104),(R Z5807 u112 112),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6755 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4238 u84 84) u112 112),(R (R (R Z7481 u44 44) u85 85) u118 118),(R (R Z191 u84 84) u100 100)⟩,⟨Z1242,Z5164,Z1242,Z1242⟩,⟨Z2339,(R (R Z6042 u70 70) u85 85),Z2339,Z2339⟩,⟨(R u63 Z3232 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z459,Z4604,Z7767,Z459⟩,⟨Z1418,(R (R Z5299 u84 84) u112 112),Z1418,Z1418⟩,⟨(R u49 Z2543 49),Z6242,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R (R Z7034 u70 70) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z613,Z4812,Z613,Z613⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5574 u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u63 Z2811 63),Z6568,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3684,Z7162,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4054 u84 84),(R Z7338 u44 44),(R u65 Z28 65)⟩,⟨Z934,(R Z5062 u84 84),Z934,Z934⟩,⟨Z2121,(R Z5844 u106 106),Z2121,Z2121⟩,⟨Z3086,(R Z6781 u85 85),Z3086,Z3086⟩⟩,⟨⟨(R Z270 u22 22),(R Z4376 u90 90),Z7604,(R Z270 u22 22)⟩,⟨Z1302,(R Z5211 u84 84),Z1302,Z1302⟩,⟨(R u46 Z2357 46),(R (R Z6094 u70 70) u118 118),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u127 Z3257 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z496,(R Z4672 u106 106),Z7816,Z496⟩,⟨(R u94 Z1483 94),Z5455,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2597 49),(R Z6298 u85 85),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z7055,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z659 79),(R Z4884 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1821 36),(R Z5633 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2881 u24 24),(R Z6656 u44 44),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3761,(R Z7187 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4142,Z7376,(R u1 Z45 1)⟩,⟨Z984,Z5101,Z984,Z984⟩,⟨(R u46 Z2155 46),Z5872,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨Z3111,Z6820,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z341 79),(R Z4442 u106 106),Z7654,(R u79 Z341 79)⟩,⟨Z1375,(R Z5236 u84 84),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6140,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z6943 u70 70) u85 85),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4726,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5507,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2656,Z6412,Z2656,Z2656⟩,⟨Z3561,Z7097,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z744 79),(R Z4917 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1905,Z5722,Z1905,Z1905⟩,⟨(R u49 Z2932 49),(R Z6713 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3817,(R Z7228 u82 82),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4196 u84 84),(R Z7431 u85 85),(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),(R Z5134 u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2238,Z5992,Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R Z6854 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4522,(R Z7685 u118 118),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1399,(R (R Z5278 u84 84) u106 106),Z1399,Z1399⟩,⟨(R u113 Z2527 113),(R Z6194 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R (R Z6999 u70 70) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z594,Z4763,Z594,Z594⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5538 u90 90) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6476 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3632,Z7129,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z762 15),(R Z4966 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u46 Z1942 46),(R Z5743 u112 112),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2980,(R Z6733 u85 85),Z2980,Z2980⟩,⟨Z3862,(R (R Z7260 u44 44) u82 82),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R Z7299 u85 85),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5027,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z5813 u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨(R u63 Z3037 63),(R Z6761 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4316 u90 90),Z7568,(R u1 Z195 1)⟩,⟨Z1273,(R (R Z5174 u106 106) u112 112),Z1273,Z1273⟩,⟨(R Z2343 u110 110),(R Z6056 u70 70),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3241 63),(R Z6891 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z471,(R Z4634 u112 112),(R Z7788 u44 44),Z471⟩,⟨Z1439,(R (R Z5308 u84 84) u112 112),Z1439,Z1439⟩,⟨(R u49 Z2547 49),Z6254,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R (R Z7038 u82 82) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z617,(R (R Z4822 u90 90) u112 112),Z617,Z617⟩,⟨(R u36 Z1771 36),(R (R Z5582 u90 90) u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u63 Z2826 63),(R Z6584 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3701,(R Z7170 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4072,Z7353,(R u65 Z32 65)⟩,⟨Z960,(R Z5068 u84 84),Z960,Z960⟩,⟨(R Z2131 u106 106),(R (R Z5848 u106 106) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3095 u44 44),(R (R Z6788 u44 44) u85 85),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z300,(R Z4386 u90 90),(R (R Z7625 u44 44) u118 118),Z300⟩,⟨(R Z1311 u30 30),(R Z5216 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u46 Z2361 46),(R Z6104 u82 82),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u127 Z3263 127),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4694 u112 112),Z7841,(R (R Z509 u90 90) u106 106)⟩,⟨(R u94 Z1530 94),Z5462,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2621 113),(R Z6312 u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3510,Z7062,Z3510,Z3510⟩⟩,⟨⟨(R u46 Z689 46),(R Z4894 u112 112),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5637 u106 106),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6672,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3765,(R (R Z7194 u82 82) u85 85),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4148,(R Z7391 u44 44),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z991 u24 24),(R (R Z5108 u90 90) u106 106),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z2212 u44 44),Z5958,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3115,Z6826,Z3115,Z3115⟩⟩,⟨⟨Z349,(R Z4456 u112 112),Z7659,Z349⟩,⟨Z1383,(R Z5245 u84 84),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6158,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),(R Z6972 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4740,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5512 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2666 36),(R Z6432 u44 44),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3578,Z7104,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z748 79),(R Z4924 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1919,Z5727,Z1919,Z1919⟩,⟨(R u113 Z2947 113),(R Z6718 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3829,(R (R Z7233 u44 44) u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z149,(R Z4202 u84 84),(R (R Z7448 u44 44) u85 85),Z149⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5142,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z6012 u44 44),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3154 127),Z6860,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4530,(R Z7739 u118 118),(R u1 Z415 1)⟩,⟨Z1403,(R Z5282 u84 84),Z1403,Z1403⟩,⟨(R u113 Z2531 113),(R Z6202 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R Z7008 u70 70),Z3372,Z3372⟩⟩,⟨⟨Z601,Z4767,Z601,Z601⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5552 u90 90) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),Z6490,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,(R Z7135 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4975 u90 90) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R Z5747 u112 112),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨Z2987,Z6739,Z2987,Z2987⟩,⟨Z3879,(R Z7266 u82 82),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4018,Z7322,(R u65 Z20 65)⟩,⟨(R Z887 u22 22),(R Z5039 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),(R Z5832 u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨(R u127 Z3051 127),Z6767,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4344 u106 106),Z7577,(R u1 Z213 1)⟩,⟨(R Z1286 u90 90),Z5178,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u46 Z2349 46),(R Z6068 u70 70),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u127 Z3249 127),(R (R Z6896 u44 44) u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z479,(R Z4652 u106 106),Z7795,Z479⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5312 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u49 Z2551 49),Z6272,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7044 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z630 15),(R Z4852 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,(R Z5601 u106 106),Z1783,Z1783⟩,⟨(R u127 Z2841 127),Z6598,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3716,(R Z7175 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,Z7359,(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z5072 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u46 Z2141 46),(R Z5853 u112 112),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3100,Z6808,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z309 15),(R Z4398 u90 90),(R Z7632 u118 118),(R u15 Z309 15)⟩,⟨Z1345,(R (R Z5226 u84 84) u90 90),Z1345,Z1345⟩,⟨(R u46 Z2365 46),Z6120,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u63 Z3267 63),(R Z6919 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4708,(R (R Z7848 u44 44) u118 118),(R u15 Z513 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5487,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2632 113),(R (R Z6330 u44 44) u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,Z7067,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z727 15),(R Z4900 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,(R Z5649 u112 112),Z1886,Z1886⟩,⟨(R u88 Z2903 88),(R (R Z6684 u44 44) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3774,(R Z7217 u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4170,(R Z7411 u85 85),(R u1 Z104 1)⟩,⟨Z1037,(R Z5113 u90 90),Z1037,Z1037⟩,⟨Z2219,Z5966,Z2219,Z2219⟩,⟨Z3119,Z6842,Z3119,Z3119⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4466,Z7666,(R (R Z377 u24 24) u40 40)⟩,⟨Z1390,(R Z5259 u84 84),Z1390,Z1390⟩,⟨(R u49 Z2511 49),Z6168,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R (R Z6977 u44 44) u70 70),Z3319,Z3319⟩⟩,⟨⟨Z579,Z4748,Z579,Z579⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5519 u90 90),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2684,Z6448,Z2684,Z2684⟩,⟨Z3595,Z7109,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4930 u84 84) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1924,(R Z5733 u106 106),Z1924,Z1924⟩,⟨(R u113 Z2956 113),(R Z6723 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3842,(R Z7248 u82 82),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4220 u84 84),(R Z7458 u85 85),(R u36 Z160 36)⟩,⟨(R u88 Z1218 88),Z5146,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z6024 u118 118),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R u127 Z3166 127),(R Z6872 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4539 u112 112),Z7747,(R u65 Z440 65)⟩,⟨Z1407,(R (R Z5288 u84 84) u112 112),Z1407,Z1407⟩,⟨(R u113 Z2535 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R (R Z7014 u70 70) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z605,(R Z4773 u84 84),Z605,Z605⟩,⟨Z1712,(R Z5558 u90 90),Z1712,Z1712⟩,⟨Z2767,Z6540,Z2767,Z2767⟩,⟨Z3660,(R Z7143 u118 118),Z3660,Z3660⟩⟩,⟨⟨(R u79 Z786 79),Z4980,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2004 104),Z5751,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2991,Z6745,Z2991,Z2991⟩,⟨Z3884,(R Z7271 u82 82),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4034 u112 112),(R Z7330 u118 118),(R u65 Z24 65)⟩,⟨Z922,(R Z5052 u112 112),Z922,Z922⟩,⟨Z2104,(R (R Z5839 u106 106) u112 112),Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R Z6774 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z256,Z4366,(R Z7595 u118 118),Z256⟩,⟨Z1292,(R Z5188 u112 112),Z1292,Z1292⟩,⟨(R u46 Z2353 46),(R (R Z6082 u44 44) u70 70),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u127 Z3253 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z483,(R (R Z4660 u106 106) u112 112),Z7807,Z483⟩,⟨(R Z1470 u30 30),(R (R Z5424 u90 90) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6284,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3491,(R Z7050 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z647 79),Z4857,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1813 u100 100),Z5607,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2850 127),(R Z6612 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3742,(R Z7180 u82 82),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4122 u84 84),Z7369,(R u1 Z41 1)⟩,⟨Z974,Z5094,Z974,Z974⟩,⟨Z2145,(R Z5865 u112 112),Z2145,Z2145⟩,⟨Z3107,Z6815,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4408 u90 90) u112 112),(R Z7647 u44 44),(R u79 Z331 79)⟩,⟨Z1366,(R (R Z5230 u84 84) u90 90),Z1366,Z1366⟩,⟨(R u46 Z2373 46),Z6132,(R u46 Z2373 46),(R u46 Z2373 46)⟩,⟨(R u63 Z3271 63),(R Z6929 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4716 u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5503 u112 112),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2636 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,(R Z7074 u85 85),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z735 15),Z4906,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,(R Z5692 u106 106),Z1897,Z1897⟩,⟨(R u49 Z2920 49),(R Z6704 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3810,(R (R Z7222 u44 44) u82 82),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4178,(R Z7424 u85 85),(R u65 Z118 65)⟩,⟨(R Z1048 u22 22),(R Z5123 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨Z3123,Z6847,Z3123,Z3123⟩⟩,⟨⟨(R u104 Z386 104),(R Z4498 u112 112),Z7677,(R u104 Z386 104)⟩,⟨Z1395,(R (R Z5264 u84 84) u112 112),Z1395,Z1395⟩,⟨(R u49 Z2522 49),(R (R Z6176 u82 82) u85 85),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3323,(R Z6992 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R Z589 u44 44),(R Z4754 u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1645 94),(R Z5534 u90 90),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6460,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3617,Z7115,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z757 79),(R Z4936 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u46 Z1932 46),(R Z5737 u106 106),(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨Z2969,(R (R Z6729 u70 70) u118 118),Z2969,Z2969⟩,⟨Z3854,(R Z7254 u82 82),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z178,(R Z4230 u84 84),(R Z7465 u85 85),Z178⟩,⟨(R u88 Z1228 88),Z5159,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u46 Z2302 46),(R (R Z6034 u70 70) u82 82),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3199 u30 30),(R Z6877 u44 44),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z449 65),Z4550,(R Z7760 u44 44),(R u65 Z449 65)⟩,⟨Z1411,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1411,Z1411⟩,⟨(R u113 Z2539 113),(R Z6230 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3395,(R Z7026 u70 70),Z3395,Z3395⟩⟩,⟨⟨Z609,(R (R Z4780 u84 84) u112 112),Z609,Z609⟩,⟨Z1757,(R (R (R Z5568 u90 90) u106 106) u112 112),Z1757,Z1757⟩,⟨(R Z2778 u22 22),Z6558,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3668,Z7151,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z792 79),(R Z5005 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2010 104),(R (R Z5798 u106 106) u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3013 u90 90),(R (R Z6749 u82 82) u85 85),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3976,(R (R Z7284 u44 44) u82 82),Z3976,Z3976⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3992,(R (R Z7292 u82 82) u118 118),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5011,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2060 104),Z5810,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z3018,(R Z6756 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4240 u84 84) u112 112),(R (R Z7486 u85 85) u118 118),(R (R Z192 u84 84) u100 100)⟩,⟨Z1247,(R Z5168 u112 112),Z1247,Z1247⟩,⟨Z2340,(R Z6050 u70 70),Z2340,Z2340⟩,⟨(R u63 Z3233 63),(R Z6885 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z462,(R Z4608 u112 112),(R Z7768 u118 118),Z462⟩,⟨Z1426,(R (R Z5303 u84 84) u112 112),Z1426,Z1426⟩,⟨(R u49 Z2544 49),Z6244,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R Z7035 u70 70),Z3418,Z3418⟩⟩,⟨⟨Z614,(R Z4815 u90 90),Z614,Z614⟩,⟨(R Z1763 u106 106),(R (R Z5577 u90 90) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,(R Z7164 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4056 u84 84),Z7340,(R u65 Z29 65)⟩,⟨Z938,(R Z5064 u84 84),Z938,Z938⟩,⟨Z2125,(R Z5845 u106 106),Z2125,Z2125⟩,⟨(R Z3092 u44 44),(R Z6783 u85 85),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4377 u90 90),Z7611,(R Z271 u22 22)⟩,⟨Z1303,(R Z5213 u84 84),Z1303,Z1303⟩,⟨(R u46 Z2358 46),(R Z6098 u70 70),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u127 Z3258 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4680 u112 112),(R Z7817 u118 118),(R Z506 u90 90)⟩,⟨Z1492,(R Z5457 u106 106),Z1492,Z1492⟩,⟨(R u49 Z2598 49),(R Z6302 u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,Z7056,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4885 u106 106) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1822 36),(R (R Z5634 u106 106) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6662,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3762,(R (R Z7189 u82 82) u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4145,(R Z7383 u44 44),(R u65 Z63 65)⟩,⟨Z985,(R Z5102 u90 90),Z985,Z985⟩,⟨Z2156,Z5890,Z2156,Z2156⟩,⟨Z3112,Z6821,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z343 79),(R Z4444 u106 106),(R Z7655 u44 44),(R u79 Z343 79)⟩,⟨Z1376,(R Z5238 u84 84),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6148,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6959 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4733,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5508,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2657 36),Z6416,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3566,Z7098,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z745 79),Z4918,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1906,Z5723,Z1906,Z1906⟩,⟨(R u113 Z2940 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3823,(R Z7229 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4198 u84 84) u90 90),(R Z7433 u85 85),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),Z5139,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2240,Z5994,Z2240,Z2240⟩,⟨(R u127 Z3151 127),Z6855,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4524,Z7686,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1400,(R Z5279 u84 84),Z1400,Z1400⟩,⟨(R u113 Z2528 113),(R Z6196 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,(R Z7000 u70 70),Z3328,Z3328⟩⟩,⟨⟨Z595,(R Z4764 u112 112),Z595,Z595⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5539 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z6482,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,Z7131,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z763 15),(R Z4968 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1943,Z5744,Z1943,Z1943⟩,⟨Z2981,Z6735,Z2981,Z2981⟩,⟨Z3864,(R Z7262 u82 82),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4000,(R Z7304 u85 85),(R u1 Z16 1)⟩,⟨Z878,Z5028,Z878,Z878⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),Z5814,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨(R u127 Z3045 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4326,Z7569,(R u1 Z200 1)⟩,⟨(R Z1282 u90 90),(R Z5175 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2344 u110 110),(R Z6062 u70 70),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3242 63),(R Z6892 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z472,(R Z4636 u112 112),(R (R Z7789 u44 44) u118 118),Z472⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5309 u84 84) u112 112),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u49 Z2548 49),Z6256,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3436,(R Z7040 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z618,(R Z4834 u112 112),Z618,Z618⟩,⟨(R u36 Z1773 36),(R (R Z5583 u90 90) u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u127 Z2834 127),Z6590,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,Z7171,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4078,Z7354,(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R Z5069 u84 84) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2133 u106 106),(R (R Z5849 u106 106) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3096 u44 44),(R Z6790 u85 85),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4390 u90 90),(R Z7626 u44 44),(R u15 Z302 15)⟩,⟨Z1341,(R (R Z5218 u84 84) u112 112),Z1341,Z1341⟩,⟨(R u46 Z2362 46),Z6106,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3264,(R (R Z6914 u70 70) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4696 u112 112),(R Z7842 u118 118),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5463,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2622 113),(R Z6316 u85 85),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3512,(R Z7063 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u94 Z703 94),Z4897,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z5643 u112 112),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u104 Z2891 104),(R Z6678 u44 44),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3769,(R (R Z7199 u82 82) u85 85),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z88,Z4158,(R Z7395 u118 118),Z88⟩,⟨(R Z992 u24 24),(R Z5110 u90 90),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2214 u44 44),Z5960,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3116,(R Z6827 u118 118),Z3116,Z3116⟩⟩,⟨⟨Z353,Z4458,(R Z7662 u44 44),Z353⟩,⟨Z1387,(R Z5246 u84 84),Z1387,Z1387⟩,⟨(R (R Z2479 u40 40) u44 44),Z6160,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R Z3316 u112 112),(R Z6973 u70 70),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z565,Z4742,Z565,Z565⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5514 u90 90) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2667 36),Z6438,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3585,(R Z7105 u118 118),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z749 79),(R Z4926 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1920,(R Z5728 u112 112),Z1920,Z1920⟩,⟨(R u113 Z2952 113),(R Z6719 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3830,(R Z7235 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4204 u84 84),(R Z7450 u85 85),(R u36 Z150 36)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5143,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),Z6018,(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3162 127),(R Z6861 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4536,Z7740,(R u1 Z426 1)⟩,⟨Z1404,(R Z5283 u84 84),Z1404,Z1404⟩,⟨(R u113 Z2532 113),(R Z6210 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3373,(R Z7010 u70 70),Z3373,Z3373⟩⟩,⟨⟨Z602,(R Z4769 u84 84),Z602,Z602⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5554 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6492,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3642,Z7136,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z767 15),(R Z4976 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,(R Z5748 u112 112),Z1977,Z1977⟩,⟨Z2988,Z6740,Z2988,Z2988⟩,⟨Z3880,(R (R Z7267 u44 44) u82 82),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4022 u106 106),Z7326,(R u65 Z21 65)⟩,⟨Z888,(R Z5041 u106 106),Z888,Z888⟩,⟨Z2083,(R Z5833 u112 112),Z2083,Z2083⟩,⟨(R u127 Z3056 127),Z6769,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4354 u112 112),Z7588,(R u65 Z233 65)⟩,⟨Z1287,(R Z5179 u112 112),Z1287,Z1287⟩,⟨(R u46 Z2350 46),(R Z6070 u70 70),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u127 Z3250 127),(R Z6898 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z480,(R Z4654 u106 106),(R Z7796 u118 118),Z480⟩,⟨(R Z1445 u84 84),(R Z5418 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2569 113),(R Z6274 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,(R Z7045 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z634 15),Z4854,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1791,Z5603,Z1791,Z1791⟩,⟨(R u127 Z2846 127),Z6600,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3719,(R Z7176 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4106 u112 112),Z7361,(R u1 Z38 1)⟩,⟨Z969,(R Z5088 u90 90),Z969,Z969⟩,⟨(R u46 Z2142 46),Z5856,(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨Z3101,Z6809,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z314 15),(R Z4400 u90 90),Z7643,(R u15 Z314 15)⟩,⟨Z1356,(R (R Z5227 u84 84) u90 90),Z1356,Z1356⟩,⟨(R u46 Z2366 46),Z6122,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R u63 Z3268 63),(R Z6920 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4710 u112 112),(R Z7852 u118 118),(R u15 Z518 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z5490 u106 106) u112 112),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2633 113),(R (R Z6332 u44 44) u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,(R Z7069 u85 85),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z728 15),Z4901,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1893,(R Z5673 u106 106),Z1893,Z1893⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6686 u44 44),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3794,(R Z7218 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4172,(R Z7415 u85 85),(R u65 Z115 65)⟩,⟨Z1038,(R Z5114 u90 90),Z1038,Z1038⟩,⟨Z2223,Z5968,Z2223,Z2223⟩,⟨Z3120,(R Z6843 u44 44),Z3120,Z3120⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4470,(R Z7673 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨Z1392,(R Z5260 u84 84),Z1392,Z1392⟩,⟨(R u49 Z2514 49),(R Z6170 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R Z6979 u70 70),Z3320,Z3320⟩⟩,⟨⟨Z586,Z4750,Z586,Z586⟩,⟨(R Z1629 u30 30),(R (R Z5525 u90 90) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2694 u100 100),Z6454,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3613,Z7110,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4933 u84 84) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u46 Z1929 46),(R (R Z5734 u106 106) u112 112),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u113 Z2958 113),(R Z6725 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3847,(R Z7249 u82 82),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4224 u84 84),(R Z7460 u85 85),(R u36 Z161 36)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5147,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),Z6026,(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨Z3175,Z6873,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),(R Z4540 u112 112),(R Z7754 u44 44),(R u65 Z441 65)⟩,⟨Z1408,(R Z5291 u84 84),Z1408,Z1408⟩,⟨(R u113 Z2536 113),(R Z6222 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,(R Z7015 u70 70),Z3380,Z3380⟩⟩,⟨⟨Z606,(R Z4775 u84 84),Z606,Z606⟩,⟨(R u36 Z1723 36),(R (R Z5562 u90 90) u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2774,Z6546,Z2774,Z2774⟩,⟨Z3661,Z7144,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z787 79),(R Z4984 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2006 104),Z5752,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2992,(R Z6746 u118 118),Z2992,Z2992⟩,⟨Z3885,(R (R Z7278 u44 44) u82 82),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4036 u112 112),Z7331,(R u65 Z25 65)⟩,⟨Z923,(R Z5058 u84 84),Z923,Z923⟩,⟨Z2105,(R Z5840 u106 106),Z2105,Z2105⟩,⟨(R u127 Z3063 127),Z6776,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z262,(R Z4370 u90 90),Z7596,Z262⟩,⟨Z1296,(R Z5189 u112 112),Z1296,Z1296⟩,⟨(R u46 Z2354 46),(R (R Z6084 u44 44) u70 70),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u127 Z3254 127),(R (R (R Z6902 u70 70) u82 82) u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z484,(R Z4662 u106 106),(R Z7809 u44 44),Z484⟩,⟨(R Z1471 u30 30),(R (R Z5427 u90 90) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2594,(R Z6286 u118 118),Z2594,Z2594⟩,⟨Z3493,(R (R Z7051 u82 82) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z648 79),Z4858,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1814 u100 100),(R Z5618 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2852 127),Z6620,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3756,(R (R Z7183 u44 44) u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4130,Z7371,(R u1 Z42 1)⟩,⟨Z978,(R Z5095 u106 106),Z978,Z978⟩,⟨Z2146,(R Z5869 u112 112),Z2146,Z2146⟩,⟨Z3108,(R Z6816 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z334 79),(R Z4418 u90 90),Z7649,(R u79 Z334 79)⟩,⟨Z1369,(R (R (R Z5231 u84 84) u90 90) u112 112),Z1369,Z1369⟩,⟨Z2401,Z6134,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z6931 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4718 u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1553,(R Z5504 u112 112),Z1553,Z1553⟩,⟨Z2645,(R Z6348 u85 85),Z2645,Z2645⟩,⟨Z3553,(R Z7079 u85 85),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z741 15),Z4910,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1899,(R Z5698 u112 112),Z1899,Z1899⟩,⟨(R u49 Z2921 49),Z6706,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3813,(R Z7224 u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4182,(R Z7426 u85 85),(R u65 Z126 65)⟩,⟨Z1129,Z5125,Z1129,Z1129⟩,⟨Z2235,Z5982,Z2235,Z2235⟩,⟨Z3124,Z6848,Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4500 u112 112),(R Z7679 u44 44),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1396,(R Z5265 u84 84),Z1396,Z1396⟩,⟨(R u49 Z2524 49),(R Z6182 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z6993 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R Z590 u44 44),Z4757,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5535 u90 90) u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6470,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3618,(R Z7116 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z759 15),(R Z4959 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u46 Z1933 46),Z5738,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2972,(R Z6730 u70 70),Z2972,Z2972⟩,⟨Z3858,(R (R Z7255 u82 82) u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4232 u84 84),(R (R Z7466 u85 85) u118 118),(R Z188 u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5160,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u46 Z2303 46),(R (R Z6036 u70 70) u82 82),(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u94 Z3210 94),(R Z6881 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4552,(R (R Z7761 u44 44) u118 118),(R u65 Z450 65)⟩,⟨Z1412,(R (R Z5295 u84 84) u106 106),Z1412,Z1412⟩,⟨(R u113 Z2540 113),(R Z6232 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R (R Z7028 u44 44) u70 70),Z3397,Z3397⟩⟩,⟨⟨Z610,(R Z4782 u84 84),Z610,Z610⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5569 u90 90) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2779 u22 22),Z6560,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3670,(R Z7158 u44 44),Z3670,Z3670⟩⟩,⟨⟨(R Z810 u112 112),Z5007,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u104 Z2013 104),(R Z5799 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6751 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3978,(R (R (R Z7285 u44 44) u82 82) u118 118),Z3978,Z3978⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33712 ok33712)
