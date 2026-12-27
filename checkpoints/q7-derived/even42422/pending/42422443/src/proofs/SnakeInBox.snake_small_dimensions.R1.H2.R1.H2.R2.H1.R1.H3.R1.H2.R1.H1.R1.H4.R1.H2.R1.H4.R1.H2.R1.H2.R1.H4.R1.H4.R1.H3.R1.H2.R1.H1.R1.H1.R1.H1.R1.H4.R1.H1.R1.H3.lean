import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 13556596796) (lf 57349)) (node (lf 127005338443943) (lf 1116978477548142616) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979639883) (lf 900822187572265018) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 828743699055018004) (lf 15906726059) (lf 15906726059))) (node (node (lf 756683911430455428) (lf 1008895937198424092) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055082509) (lf 9150341751067296202780) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716463577138528272) (lf 1008922872280514644) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 9298276040563618513108) (lf 1044926379994693668) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 720655664502898824) (lf 123158389325900) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825508373) (lf 8264979106917989695528) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029609626) (lf 630578717038575624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 1044926379994775590) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85835946946058649289785356) (lf 7822194185559232315408) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1507488) (lf 8265096202707324796972) (lf 1507488) (lf 1507488)) (node (lf 1892515) (lf 134149546344456) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 990900775847247920) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3375485) (lf 134153572876356) (lf 1597579)) (node (lf 57727649128487) (lf 94565516541976) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458688581) (lf 1117002666804346952) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016824868412175078228012) (lf 1044916484390125588) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624500363) (lf 900827139401121836) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349415) (lf 927827290380402716) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 1135043453861691504) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 120952453464100) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1008926176385433690) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 8265096200508301541416) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555702301) (lf 74770012209160) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105595) (lf 127554489745446) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489035404) (lf 9297942718657935556624) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 97926681115943860034904130) (lf 9150404811357684154414) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906709733) (lf 1062926485121433612) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 101167015591986) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 819744752043212816) (lf 134154512400466) (lf 10000343173)) (node (lf 128104447402121) (lf 1008916274136809496) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 9298276015816687157320) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 9002839851673342902292) (lf 16040714415) (lf 16040714415))) (node (node (lf 95118293049477) (lf 981880387217866798) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695688721) (lf 8265123215508996046876) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007206597) (lf 778276) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303956185273) (lf 1098979471933243428) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838921751) (lf 927820693310210064) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 783720898263105580) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520916) (lf 9002758780282980319240) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050873) (lf 8560172049193664806954) (lf 17249050873) (lf 17249050873))) (node (node (lf 999887088542466190) (lf 900799097828081680) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 113812943986823) (lf 954858786031042606) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 909804095509233676) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 134152364916786) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 95668450738200) (lf 11208417415) (lf 11208417415)) (node (lf 129205167055019) (lf 117655261069336) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583948873) (lf 1117015860944044108) (lf 7583948873) (lf 7583948873)) (node (lf 16846315731) (lf 120956211920916) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 1135014320964337722) (lf 13892706439) (lf 13892706439)) (node (lf 837769598262853778) (lf 9150359772062875484200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951382) (lf 1044942872669577284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 1062960569982205988) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 6420223621556246741008) (lf 6107144219) (lf 6107144219)) (node (lf 137451504287898) (lf 900814488574951468) (lf 137451504287898) (lf 137451504287898)) (node (lf 123709958095008) (lf 7231952413996934955016) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326221) (lf 1044936275599491120) (lf 3326221) (lf 3326221))) (node (node (lf 352291) (lf 8265105194513416765456) (lf 352291) (lf 352291)) (node (lf 7047028805) (lf 954863182198439990) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899561) (lf 8560172032700990390284) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359063) (lf 8117513249515194957880) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 15838576700) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 900812289282998296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233316286277107722) (lf 1116994970222952506) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 1044916484390027284) (lf 16846250155) (lf 16846250155))) (node (node (lf 900812294115631236) (lf 774711505823563816) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 59926672416781) (lf 8264916049926136627228) (lf 59926672416781) (lf 59926672416781)) (node (lf 102158438020456222074355730) (lf 8265123247394833252438) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135041812513980628) (lf 828755793682972708) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5570207763) (lf 954876383787122766) (lf 5570207763) (lf 5570207763)) (node (lf 7852236837) (lf 7822320299542938452008) (lf 7852236837) (lf 7852236837)) (node (lf 53332555817037) (lf 7231754255613330292744) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104664527069) (lf 8560118003799113007142) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663780156267462668) (lf 774698308261478416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17181376672) (lf 963864885774172204) (lf 17181376672) (lf 17181376672)) (node (lf 1990851) (lf 666609713080860684) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 1098989367538040880) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3473789) (lf 115462009143366) (lf 1089541)) (node (lf 31339370061861) (lf 1008901980485435416) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132458688525) (lf 8265096218100487585864) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554371817700) (lf 801722101559345172) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 42333143965709) (lf 981891932693938220) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 1008892084881031196) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 666609717040283660) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 828760191729549348) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5704491029) (lf 1117015865977405536) (lf 5704491029) (lf 5704491029)) (node (lf 1107986675685277862) (lf 8265105207707556298792) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718556701) (lf 882780298319003656) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 828755793683021866) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 8264961079325340647440) (lf 221207) (lf 221207)) (node (lf 125908377215173) (lf 8265042160611307880494) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 91268860657676) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 990889780730888242) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 927848735286345744) (lf 129757942218856) (lf 13221666949)) (node (lf 127554691580040) (lf 116553870311448) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405532717199) (lf 1117005965339246668) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584194609) (lf 990873288056471572) (lf 7584194609) (lf 7584194609))) (node (node (lf 774704907479523466) (lf 1135002774548742190) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62125695639569) (lf 9298167905236374257692) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098999269653364932) (lf 882796792805621798) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1121531563521933496) (lf 491556) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642887) (lf 1116971880478343184) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297257) (lf 8264925065921484406828) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826911) (lf 882780298319101960) (lf 1826911) (lf 1826911)) (node (lf 2105593) (lf 8707908131370195288106) (lf 2105593) (lf 2105593))) (node (node (lf 6509830173) (lf 954842291477512208) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 963865985285799982) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 1062926485121531916) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162443) (lf 990893079265771576) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 123156241842200) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 1117015860944044056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948817) (lf 1135043453861691468) (lf 7583948817) (lf 7583948817)) (node (lf 2007157) (lf 8560280123490093989908) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854093) (lf 954873085252239432) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094107699) (lf 783718699239850024) (lf 4094107699) (lf 4094107699)) (node (lf 67626206978075) (lf 13556768842) (lf 67626206978075) (lf 67626206978075)) (node (lf 2072701) (lf 15570108452) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 7822176171160722800656) (lf 12550643867) (lf 12550643867)) (node (lf 4094124061) (lf 9150485875051465343020) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 9127297032) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 491568) (lf 3424537) (lf 3424537))) (node (node (lf 3020234789) (lf 9298140877041540218896) (lf 3020234789) (lf 3020234789)) (node (lf 128106595147973) (lf 1116992771199696950) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425576) (lf 8707773006888699510796) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359067) (lf 129754720993336) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 111063828348996) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1116985074618007576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 8265096210403906191418) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722662989) (lf 7231871355800711905300) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5033517067) (lf 963862690173468712) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723149) (lf 8264925057125391384604) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361361107) (lf 1117010363386036310) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 1062942977795899428) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1135020368882270286) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 927833887450169384) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 6124985639985762959368) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548161054703836) (lf 7453367402570055188518) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521223348365) (lf 7379481334988652527632) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 9298167914032467279916) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 765688905285795852) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 15570108464) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 134153707094086) (lf 4630585349)) (node (lf 57728185999397) (lf 1008906378532012056) (lf 57728185999397) (lf 57728185999397)) (node (lf 5167947789) (lf 8265105225299742343240) (lf 5167947789) (lf 5167947789)) (node (lf 1135037413930598572) (lf 8560090972305744085012) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 81000834017453136196747268) (lf 107213927350316) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130853629149326) (lf 8265069172313467502620) (lf 130853629149326) (lf 130853629149326)) (node (lf 51132995510293) (lf 1044912086343999500) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259417144) (lf 1044932977064558628) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85771907383428) (lf 138549404860528) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 1008898683024703528) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 1062924286098178056) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 1062942977795948586) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 837748700628860944) (lf 1319067) (lf 1319067)) (node (lf 1026930679425286276) (lf 1008901980485681198) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 6789167508031340363788) (lf 7047274535) (lf 7047274535)) (node (lf 3440955) (lf 107764085456946) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764803079) (lf 89619862257680) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 138546787221528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998050958) (lf 1117009263874179148) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 107762072190996) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 100066497790006) (lf 3154255887) (lf 3154255887)) (node (lf 11216124826914660876304) (lf 6420241649148895789096) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1098999269653250196) (lf 129749620613168) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615707) (lf 134148203708452) (lf 8389615707) (lf 8389615707))) (node (node (lf 84626873552489231146975240) (lf 702640711807500304) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 819749695282135084) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1098953083654111240) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 1044932977064558640) (lf 3293443) (lf 3293443))) (node (node (lf 10805813393) (lf 1116971880478769168) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 9298167915131978907694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807456308923179341512744) (lf 7453313345080875483148) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178833) (lf 7748515317645549535288) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605869319544422404) (lf 136352529055768) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131661) (lf 1135043453861691416) (lf 26941055131661) (lf 26941055131661)) (node (lf 7584096333) (lf 8265123242996786741326) (lf 7584096333) (lf 7584096333)) (node (lf 8389566549) (lf 91262686642212) (lf 8389566549) (lf 8389566549))) (node (node (lf 1140957193) (lf 1008916278633300040) (lf 1140957193) (lf 1140957193)) (node (lf 4094058517) (lf 9150368779262130241576) (lf 4094058517) (lf 4094058517)) (node (lf 138003542139091) (lf 14093639762) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 1062977062656868388) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627467) (lf 9150341744470226436112) (lf 12550627467) (lf 12550627467)) (node (lf 4094009373) (lf 1008900880974053420) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 8560172030501967134728) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 134148203708464) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 1116971880479064080) (lf 1368103) (lf 1368103)) (node (lf 127556839325892) (lf 8265096208204882935862) (lf 127556839325892) (lf 127556839325892)) (node (lf 1117020815994978472) (lf 134149814779916) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3440993) (lf 9003056044246666379320) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 115461874925636) (lf 1335431)) (node (lf 22542605918217) (lf 94563100622872) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996997) (lf 954873077803089992) (lf 5167996997) (lf 5167996997)) (node (lf 68726792233005) (lf 882786895388868628) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 783720904101576748) (lf 13624254603) (lf 13624254603)) (node (lf 15839109290) (lf 8264979100320919928860) (lf 15839109290) (lf 15839109290)) (node (lf 8929206034056162730178) (lf 9298167939321234718810) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 4026925092) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 1135023667417153620) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 1134999473396219944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767885) (lf 7231790284410349322248) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007735) (lf 108862791794726) (lf 1007735) (lf 1007735))) (node (node (lf 8117288054694580748428) (lf 7895990169053459496976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 819750794793762862) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 882782497342259212) (lf 7315693605) (lf 7315693605)) (node (lf 3440943) (lf 1062970465587003440) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483200005) (lf 756694357259911184) (lf 134153975529546) (lf 2483200005)) (node (lf 57727649128457) (lf 1008908577555300376) (lf 57727649128457) (lf 57727649128457)) (node (lf 59929625468997) (lf 9150593976835685220424) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943823) (lf 7231952420594004721684) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049483) (lf 837765199141748782) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189365777) (lf 954848890426392604) (lf 26941189365777) (lf 26941189365777)) (node (lf 134705007206611) (lf 9932890132) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775456441) (lf 882806686598234148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 954848892909928580) (lf 783705503086870544) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772715033) (lf 1134999473396514856) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218709) (lf 7453232278088559411208) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067553) (lf 11408998442) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269911) (lf 900799095412162576) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 7822347324439237607470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 8707628891700623392780) (lf 15638257863) (lf 15638257863)) (node (lf 3178821) (lf 115460666966066) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 1135014318145765392) (lf 11208302727) (lf 11208302727)) (node (lf 129204361732267) (lf 1008922871206674456) (lf 129204361732267) (lf 129204361732267)) (node (lf 6510207053) (lf 1008926169741606988) (lf 6510207053) (lf 6510207053)) (node (lf 16443662547) (lf 108861583835156) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 102265521045562) (lf 13892722831) (lf 13892722831)) (node (lf 7717969971) (lf 7600833269868454576168) (lf 7717969971) (lf 7717969971)) (node (lf 118211661586583) (lf 891820484734795844) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 1062957271447273508) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345598984) (lf 702640714223419408) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 102816351084699) (lf 837764093791649836) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 8560090965708674318344) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 891813885987192880) (lf 3293449) (lf 3293449))) (node (node (lf 15100813457) (lf 9150512881256066826256) (lf 15100813457) (lf 15100813457)) (node (lf 40136939708425) (lf 837769591349788726) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 1062926485121630220) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227987) (lf 9002893914660080746552) (lf 3227987) (lf 3227987)))) (node (node (node (lf 92918464454789) (lf 837759151358033948) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964965) (lf 7822176177757792567324) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510157841) (lf 1117005965339525198) (lf 6510157841) (lf 6510157841)) (node (lf 139104933028069) (lf 882796790993436708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3288604689) (lf 116561319460940) (lf 3288604689) (lf 3288604689)) (node (lf 7852154901) (lf 8264961092519480180776) (lf 7852154901) (lf 7852154901)) (node (lf 120410684874907) (lf 16375513183) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 882796790993518630) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 6862963493724590800912) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 7822347323339725979692) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 8560181037701221892104) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 1044942872669356080) (lf 3359007) (lf 3359007))) (node (node (lf 88859811084653856798556166) (lf 783712100156669976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127556839309448) (lf 9150593966940080570422) (lf 127556839309448) (lf 127556839309448)) (node (lf 7181262891) (lf 747678904554389524) (lf 7181262891) (lf 7181262891)) (node (lf 3309923) (lf 13153894460) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 14093533244) (lf 90117)) (node (lf 100617059360903) (lf 774711497837576216) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385855918146) (lf 981886979388571706) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 81367887282196) (lf 16040943819) (lf 16040943819))) (node (node (lf 900799099506311300) (lf 1008913529384468508) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416805) (lf 9297915703657241051164) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 9298167936022699835476) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863588) (lf 1062940778772611108) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 87970662170764) (lf 10939662412) (lf 87970662170764) (lf 87970662170764)) (node (lf 7852204069) (lf 837761897184313384) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956382669815962) (lf 6567671468958578475016) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 801731997163995174) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127537679366701088780) (lf 7895981161854204739600) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2097336) (lf 954857686519414828) (lf 2097336) (lf 2097336)) (node (lf 1990891) (lf 8707908112678497615880) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 13556596784) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3391869) (lf 8560280149878373056580) (lf 1335443)) (node (lf 31338833174537) (lf 1116987273641295896) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710789) (lf 1135017065582264392) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623227781164) (lf 1062930883168043028) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1155085) (lf 94568939356204) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 954848888547278876) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995625029) (lf 882780300131205128) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 127550328537124) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946361877) (lf 119857707090010) (lf 1946361877) (lf 1946361877)) (node (lf 135802102669479) (lf 954855487496159272) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 801715503818375176) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 129753513033766) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 7379517363785671557136) (lf 270363) (lf 270363)) (node (lf 97926681079912863791333380) (lf 8264979110216524578862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1098955282677268492) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 9002839868166017318962) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 837759150552727568) (lf 127558113624156) (lf 13221568645)) (node (lf 128105521160329) (lf 109958679560216) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302214727) (lf 954876376337989708) (lf 5302214727) (lf 5302214727)) (node (lf 1076488969238724782) (lf 882786895388966932) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6346382602072256233604) (lf 1008901984982138926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055115281) (lf 9298140883638609985564) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510330671253) (lf 127550328922148) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284712) (lf 107756703416356) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159251) (lf 954842291477086224) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 7600842279266732589100) (lf 66524279021593) (lf 66524279021593)) (node (lf 1008927827197329564) (lf 801715503818473480) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050849) (lf 120957688315946) (lf 17249050849) (lf 17249050849))) (node (node (lf 1318945) (lf 9150485859658302554128) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 9150539919346505515054) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 9395634188) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 9003001997752602951730) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 107214866432024) (lf 13355901063) (lf 13355901063)) (node (lf 6862972516324592599178) (lf 1008926169741606936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302198289) (lf 1135030259721961548) (lf 5302198289) (lf 5302198289)) (node (lf 16846315699) (lf 127553281785876) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 109962102145096) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322978) (lf 9297933724652820332584) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553853078) (lf 1062957271447494724) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 1098989367538040868) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 7379454313390888255504) (lf 6107389979) (lf 6107389979)) (node (lf 137451504222362) (lf 7600959372857044434988) (lf 137451504222362) (lf 137451504222362)) (node (lf 1153045214564941984) (lf 101164197019656) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326229) (lf 1062950674377408560) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 963849492611383312) (lf 1368227) (lf 1368227)) (node (lf 4899512329) (lf 981884780365316150) (lf 4899512329) (lf 4899512329)) (node (lf 128108474212521) (lf 8707745985290935238668) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424599) (lf 9002956965054864048184) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 16375513148) (lf 1106053)) (node (lf 8486322024707362447522) (lf 92364077334552) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 1135009369000869946) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 1098959680723779604) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 783718705078321192) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 774704905331245084) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410953392339) (lf 1008923971792142422) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982748884) (lf 93462515236900) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5570453523) (lf 1008919577168183374) (lf 5570453523) (lf 5570453523)) (node (lf 7852236821) (lf 8265042157312772997160) (lf 7852236821) (lf 7852236821)) (node (lf 68725987057755) (lf 8707493781512778776584) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975724) (lf 11140562982) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127663781805736230924) (lf 9150359758868735950864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1597507) (lf 981879284283686956) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 666609713886167052) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 14093533232) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3506557) (lf 120959567364166) (lf 872488965)) (node (lf 26940786647049) (lf 95665028186136) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 954873079682203720) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598572) (lf 7231925398996240449556) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 42334217707533) (lf 1008900885470511148) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 85769423781916) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 76972189581324) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943288) (lf 97860561813540) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980732527781374738436) (lf 1135030262339436640) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107986675685277846) (lf 963862686750916648) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718491165) (lf 9127100424) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 93462515286058) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 819734304535265296) (lf 778267) (lf 778267)) (node (lf 117111478853765) (lf 900815590502498350) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 8560036924712169029644) (lf 16443547845) (lf 16443547845)) (node (lf 3522871) (lf 1044932977064640562) (lf 3522871) (lf 3522871)))) (node (node (node (lf 882786900221427845) (lf 981891930814890000) (lf 134155988795496) (lf 882786900221427845)) (node (lf 127555698237576) (lf 123151745384472) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405532684431) (lf 981901273039798348) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584161841) (lf 1098959680723976212) (lf 7584161841) (lf 7584161841))) (node (node (lf 774704907278172292) (lf 981884785264377910) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11215841098488869093392) (lf 1116978477548830748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 990909030104334484) (lf 882798991828877354) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315186360) (lf 120952453562404) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429905047) (lf 6198808649475800924176) (lf 14429905047) (lf 14429905047)) (node (lf 16711622825) (lf 783720900679024684) (lf 16711622825) (lf 16711622825)) (node (lf 794719) (lf 9127198728) (lf 794719) (lf 794719)) (node (lf 2105569) (lf 828760191729549360) (lf 2105569) (lf 2105569))) (node (node (lf 2214797329) (lf 981863889644388368) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489772093634) (lf 8265123225404600696878) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642281) (lf 1098955282677366796) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195211) (lf 1062950674377441336) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666230281) (lf 123158389325848) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 1135030259721961496) (lf 1417261) (lf 1417261)) (node (lf 6510190665) (lf 8265096221399022469198) (lf 6510190665) (lf 6510190665)) (node (lf 68727597867093) (lf 9003001981259928535060) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854089) (lf 963880284506996808) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825623077) (lf 7895990182247599030312) (lf 3825623077) (lf 3825623077)) (node (lf 67626072694859) (lf 990902975072010314) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 15838576676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 7895963147455695224848) (lf 14698127515) (lf 14698127515)) (node (lf 8389107771) (lf 927836086473424940) (lf 8389107771) (lf 8389107771)) (node (lf 876645) (lf 1044909887320457224) (lf 876645) (lf 876645)) (node (lf 3490073) (lf 120952453562416) (lf 3490073) (lf 3490073))) (node (node (lf 2751766533) (lf 1008885488885170192) (lf 2751766533) (lf 2751766533)) (node (lf 110514274869385) (lf 1135007169977614390) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 120955675049996) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3318163) (lf 134152767569976) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 8117477227315245695044) (lf 1597573)) (node (lf 1384489) (lf 1134999473395925016) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 1008908578629353530) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930637) (lf 91269397528596) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 1008898686447255592) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 783712104586002460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 120410819158163) (lf 1135024762163953750) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130803) (lf 1098971775351734308) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 981901280086278228) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 1008898681950797864) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605901) (lf 666607514862911496) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609204256988) (lf 107763280150566) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506840682637) (lf 783705505100316688) (lf 121506840682637) (lf 121506840682637)) (node (lf 680003) (lf 1116987273641852972) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 76969035464716) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 15838576688) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 8707908146763358076998) (lf 1409392645)) (node (lf 57727112224777) (lf 100063074762776) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315628109) (lf 8265123239698251857992) (lf 7315628109) (lf 7315628109)) (node (lf 138554371768492) (lf 8707664924895688933396) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 81000834017453136398098436) (lf 1116987276527599660) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130853629116558) (lf 927827292662120476) (lf 130853629116558) (lf 130853629116558)) (node (lf 64327135043605) (lf 1062926485121916940) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710125199416) (lf 1062947375842476068) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 954848892909928580) (lf 702640708586242064) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655849) (lf 9150593959243499175976) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766869) (lf 1098953083654012936) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058960071049438) (lf 801734196187250730) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1319063) (lf 7822257235954015617040) (lf 1319063) (lf 1319063)) (node (lf 8412670170696942895236) (lf 95665028431918) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 765688906493804556) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 108863597101106) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 107212048302096) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 1008919572671741976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998018190) (lf 1135023662652096588) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 8560172037099036901396) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 1135007172595253302) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 6715389554328785485864) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 11946156082) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 909834881834975268) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330320810210796666888) (lf 7822122127965194256400) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94902964506261946789871642) (lf 7822239236948668891180) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843423) (lf 801715504489578504) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 1098976173398310960) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 1134986279256686608) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 1116988373153480750) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 101164465455116) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211601) (lf 107764488110136) (lf 3211601) (lf 3211601)))) (node (node (node (lf 92918464454791) (lf 774708756574732316) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416811) (lf 6346436651858344083484) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510190609) (lf 1008919573745631310) (lf 6510190609) (lf 6510190609)) (node (lf 139104933028083) (lf 801731996492808228) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2214731789) (lf 109964249923656) (lf 2214731789) (lf 2214731789)) (node (lf 7852236851) (lf 9297942731852075089960) (lf 7852236851) (lf 7852236851)) (node (lf 138003542139083) (lf 14764728412) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419804) (lf 1099005860212703268) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111115) (lf 9297915697060171284496) (lf 14698111115) (lf 14698111115)) (node (lf 8389107757) (lf 94565516804140) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 8707745983091911983112) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 909834881834975280) (lf 3440925) (lf 3440925))) (node (node (lf 30239724216359) (lf 1134986279256981520) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514207752328) (lf 954863184077553718) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925227) (lf 8560280119092047478796) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 9003074058645175894072) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 120959433146436) (lf 1597575)) (node (lf 57727112241189) (lf 927836086473162776) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241755211) (lf 981894675969966152) (lf 6241755211) (lf 6241755211)) (node (lf 110016824881924623630630956) (lf 891794094777827348) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476787339) (lf 819749701120606252) (lf 11476787339) (lf 11476787339)) (node (lf 129753983303820) (lf 900805692481929244) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929188018558074372242) (lf 1117015860944175200) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 107756703318052) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 1008923975214694486) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 7822347321140702724136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057749) (lf 8559955857719852957704) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007711) (lf 8560199068592405823526) (lf 1007711) (lf 1007711))) (node (node (lf 990879889489084564) (lf 8264925050528321617936) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 909804095509135372) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 1062977062656868400) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630683653) (lf 774708755769425936) (lf 8707854105766852788298) (lf 4630683653)) (node (lf 57728185999369) (lf 1116994970222805016) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458639373) (lf 9298167929425630068808) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943791) (lf 7748461254658811691028) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 900827139535339566) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695688749) (lf 9150539909450900865052) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470319301) (lf 1044916484390510612) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303956283625) (lf 12348489764) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 116558702747780) (lf 819734300642705424) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279136281) (lf 9298275998224501112872) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890928797) (lf 91268592222216) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034801) (lf 1062942977796046890) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 7600959357463881646096) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 8265069182209072152622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 828739301008605196) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 120958225186866) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 92369915805720) (lf 13355786375) (lf 13355786375)) (node (lf 102815948431499) (lf 116555749425176) (lf 102815948431499) (lf 102815948431499)) (node (lf 7583948877) (lf 119854284357708) (lf 7583948877) (lf 7583948877)) (node (lf 16443662515) (lf 9002902902068126203924) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 1116994973108994106) (lf 11745222795) (lf 11745222795)) (node (lf 102816619585683) (lf 7895981175048344272936) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 909834883244310596) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 13288128548) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345582600) (lf 9150287701274697891856) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001260109995) (lf 7822257251347178405932) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 8707664918298619166728) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 909828284765110320) (lf 3178765) (lf 3178765))) (node (node (lf 1843361) (lf 954842293356625936) (lf 1843361) (lf 1843361)) (node (lf 7047028807) (lf 900819986133090358) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 7453367388276404027404) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375445) (lf 108863999754296) (lf 3375445) (lf 3375445)))) (node (node (node (lf 110510650499205) (lf 107212853313564) (lf 110510650499205) (lf 110510650499205)) (node (lf 59927477723179) (lf 7895963154052764991516) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583899665) (lf 8265105231896812109908) (lf 7583899665) (lf 7583899665)) (node (lf 139104933028053) (lf 909818389160312868) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724190736521) (lf 117660831105100) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094107685) (lf 819747498674798632) (lf 4094107685) (lf 4094107685)) (node (lf 9224371956933029675210) (lf 1062970465587028060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 909818389160394790) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237020685) (lf 7379472327789397770256) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 8265069181109560524844) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 8707773004689676255240) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 1062957271447273520) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120682653817520134) (lf 85767007469592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 1116992771199991862) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 765693303332306964) (lf 16040960235) (lf 16040960235)) (node (lf 3178857) (lf 1062957271447273532) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 14764703804) (lf 286725)) (node (lf 127005875364007) (lf 783718697226534936) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 1008908577555447866) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 882786895388770324) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812293645844612) (lf 89620667564060) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350157) (lf 774704902915325980) (lf 33538393350157) (lf 33538393350157)) (node (lf 50033618231379) (lf 1117009263874408532) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 1098969576328445988) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 87970662170760) (lf 13087146060) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852204053) (lf 900812289551695912) (lf 7852204053) (lf 7852204053)) (node (lf 1810525) (lf 6789032397843495747592) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 7231952430489609371686) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280084) (lf 8043555114444149587984) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17181376672) (lf 9150539918246993887276) (lf 17181376672) (lf 17181376672)) (node (lf 1925315) (lf 9003056017858387312648) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 990902974870536240) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3416479) (lf 8707854102468317904964) (lf 1597587)) (node (lf 57728185999399) (lf 819750793317302296) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336231399437) (lf 8265069196502723313736) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639725) (lf 1098959680723877908) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15944059559941) (lf 107213927055404) (lf 15944059559941) (lf 15944059559941)) (node (lf 91277957943850287122137102) (lf 963856087936237596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045651) (lf 9127583752) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 129749620228132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46731190542357) (lf 123156241973344) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 9150539916047970631720) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718556749) (lf 828737101985251336) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105583) (lf 8707908129171172032550) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 819734302119346192) (lf 270359) (lf 270359)) (node (lf 97926681115941660810297348) (lf 837765195719196718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 747674507178983436) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 882803388063383602) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 900827137522073616) (lf 129757136912476) (lf 10000375941)) (node (lf 101166412513416) (lf 1117002666804314136) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405532717255) (lf 1008919572671742028) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194665) (lf 909808493555843092) (lf 7584194665) (lf 7584194665))) (node (node (lf 702640716170477700) (lf 95668451278894) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695672361) (lf 1008892085954936860) (lf 62125695672361) (lf 62125695672361)) (node (lf 134705007206549) (lf 129749620613156) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445854497302812360888) (lf 108856349261860) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642899) (lf 1008885487810838544) (lf 14429642899) (lf 14429642899)) (node (lf 12416639145) (lf 7822203208151649861676) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520860) (lf 828737101985349640) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105597) (lf 129753781469226) (lf 2105597) (lf 2105597))) (node (node (lf 2214830105) (lf 9298059812248247402512) (lf 2214830105) (lf 2214830105)) (node (lf 118210990497927) (lf 9298113871936450363438) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 990868890009862156) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 9003056040948131495986) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 10939367448) (lf 13356032135) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 1117012562409111576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7584096335) (lf 136347495825484) (lf 7584096335) (lf 7584096335)) (node (lf 16309182643) (lf 129752305074196) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 109964249628744) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089971177395601554) (lf 6715398561528040243240) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 13288333382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 14093533220) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 756683907336044560) (lf 10537361555) (lf 10537361555)) (node (lf 1126002723126591642) (lf 8265042159511796252716) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153045214564941984) (lf 8560117987306438590472) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375385) (lf 1098979471933243440) (lf 3375385) (lf 3375385))) (node (node (lf 1400995) (lf 8265123208911926280208) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 1008906378532192310) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 111060070252556) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490135) (lf 120958627840056) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1098999263142838332) (lf 1138821)) (node (lf 8486285992611741450374) (lf 1008898681950502936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 8265069188806141919290) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 747678905225494548) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 819747502097350696) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723173) (lf 783712102170083356) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605092925651) (lf 9150593984532266614870) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 882798990016725028) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 1008919579315667022) (lf 10134659219) (lf 10134659219)) (node (lf 7852040213) (lf 900812291967615016) (lf 7852040213) (lf 7852040213)) (node (lf 53332555816989) (lf 9002641686692668473352) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975708) (lf 1044926379994873894) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86322065875085) (lf 9297933711458680799248) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 1008900882047959084) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 81373255860236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 1098993765584617520) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 127556637229126) (lf 1409359877)) (node (lf 57727649128485) (lf 1116988373152940056) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241755205) (lf 9150539933640156676168) (lf 6241755205) (lf 6241755205)) (node (lf 130307833233580) (lf 7305712375291212873748) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 81000834017446539126980612) (lf 1008913530458210348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218677297294) (lf 1116978477548535836) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327135158293) (lf 882782499154460684) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515448) (lf 11945787428) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117108525670547) (lf 1135030264486920288) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986675685179542) (lf 9298122875837170237480) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709890978005) (lf 990866690986508296) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056415) (lf 11408900138) (lf 2056415) (lf 2056415))) (node (node (lf 778263) (lf 9150404794865009737744) (lf 778263) (lf 778263)) (node (lf 1026937276696404162) (lf 927837185985052718) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1099008067021611204) (lf 8707610877302113878028) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3359035) (lf 1062947375842558002) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 1008895936393117712) (lf 134156257230956) (lf 1105927)) (node (lf 1400875) (lf 7516815384) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 1008922871206674508) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8657969201) (lf 7305793440084505690132) (lf 8657969201) (lf 8657969201))) (node (node (lf 774704907479523460) (lf 1008906383028650038) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11216124826914795126824) (lf 1134992876326748188) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1098999269653364884) (lf 11409285162) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410180968632) (lf 127550328635428) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 963870385950048390) (lf 6346382602065745772560) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475176) (lf 9150368781461153497132) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 990866690986606600) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 97860561813552) (lf 3187075) (lf 3187075))) (node (node (lf 6509830169) (lf 1008885487811264528) (lf 6509830169) (lf 6509830169)) (node (lf 8486430125394151096454) (lf 1008901981559586862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 7231952416195958210572) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244363) (lf 1098979471933276216) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40133852274697) (lf 10939662360) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131685) (lf 136347495825432) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583932489) (lf 954876378217087054) (lf 7583932489) (lf 7583932489)) (node (lf 8389599349) (lf 8707908119275567382548) (lf 8389599349) (lf 8389599349))) (node (node (lf 3288473615) (lf 981894680869027912) (lf 3288473615) (lf 3288473615)) (node (lf 7852204083) (lf 8264925063722461151272) (lf 7852204083) (lf 7852204083)) (node (lf 104576584825608357357961242) (lf 1044946171204460618) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 16375513124) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 8264898028930557345808) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 954857684640301100) (lf 33539064438813) (lf 33539064438813)) (node (lf 876647) (lf 7305793433487435923464) (lf 876647) (lf 876647)) (node (lf 3522841) (lf 127550328635440) (lf 3522841) (lf 3522841))) (node (node (lf 6778331173) (lf 9150593946049359642640) (lf 6778331173) (lf 6778331173)) (node (lf 128106595147913) (lf 8265069186607118663734) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 127552744914956) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375457) (lf 8707854095871248138296) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 8560199085085080240196) (lf 1138823)) (node (lf 26940786663461) (lf 783720896249823256) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 9298167921729048674362) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930605) (lf 828743699055116308) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403029131) (lf 92369916395560) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 819740899189112860) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410953375891) (lf 1008926170815397978) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 97859890708516) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 1008922875703066708) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 92366493548584) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398229021) (lf 6567707497755597504520) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056887) (lf 8560172046994641551398) (lf 1056887) (lf 1056887))) (node (node (lf 121506572181645) (lf 7600842263873569800208) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 1135001672419770412) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 828739301008506892) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 16375513136) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 95668450910254) (lf 120959835799626) (lf 2483134469)) (node (lf 31339370061833) (lf 1116992771199516696) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241755149) (lf 981894677446475848) (lf 6241755149) (lf 6241755149)) (node (lf 1957999) (lf 9002812830075578630164) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 1135001675037114412) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071952929991475342) (lf 8043735265026314502172) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308438262509879316) (lf 828743701672427540) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905775554793) (lf 1098976173398310948) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 116558702747794) (lf 756683904919994384) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825655833) (lf 9298167911833444024360) (lf 3825655833) (lf 3825655833)) (node (lf 121510733455517) (lf 6789149491433807593480) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067577) (lf 101166478721066) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 8264979093723850162192) (lf 1319055) (lf 1319055)) (node (lf 1026937276495052932) (lf 1116988373153185838) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 7231889365801174908940) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 9002902918560800620594) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 1116982327450206224) (lf 9597689991) (lf 9597689991)) (node (lf 102816082665643) (lf 113257214492696) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092016033906830) (lf 1008923970718318668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 8707745989688981749780) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 900827140340645946) (lf 9731956871) (lf 9731956871)) (node (lf 3959873587) (lf 7379472340983537303592) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248573974) (lf 778300) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 13153894436) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598996) (lf 8043483056850111528976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550665754) (lf 8264961094718503436332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 7231925392399170682888) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 101159096746032) (lf 3178761) (lf 3178761))) (node (node (lf 15100813469) (lf 8265069165716397735952) (lf 15100813469) (lf 15100813469)) (node (lf 4899528773) (lf 1135002771931398190) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205487591464) (lf 8707691942095406694412) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244369) (lf 8117450199120411656248) (lf 3244369) (lf 3244369)))) (node (node (node (lf 110510650499207) (lf 783715955829489692) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538124898341) (lf 7379454319987958022172) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583932433) (lf 9150593980134220103758) (lf 7583932433) (lf 7583932433)) (node (lf 136905641320661) (lf 828753594659684388) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3288473613) (lf 1135017070347386952) (lf 3288473613) (lf 3288473613)) (node (lf 3422855189) (lf 819747496258879528) (lf 3422855189) (lf 3422855189)) (node (lf 121510733373595) (lf 15570108511) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 828753594659766310) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698373275) (lf 6420241635954756255760) (lf 14698373275) (lf 14698373275)) (node (lf 8389107741) (lf 1116987273641558060) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 9002893888271801679880) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 13153894448) (lf 3490077) (lf 3490077))) (node (node (lf 30239321546759) (lf 756690501989793816) (lf 30239321546759) (lf 30239321546759)) (node (lf 1044945627757707400) (lf 963870383332311094) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742795) (lf 8707854071681992327180) (lf 7315742795) (lf 7315742795)) (node (lf 3539297) (lf 891820483057057852) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 127556503011396) (lf 1204363)) (node (lf 31339370061863) (lf 954857684640038936) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315497035) (lf 1008916274136842312) (lf 7315497035) (lf 7315497035)) (node (lf 110016382146554406048989228) (lf 9932505108) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476885643) (lf 837764099630121004) (lf 11476885643) (lf 11476885643)) (node (lf 15839109260) (lf 8265042150715703230492) (lf 15839109260) (lf 15839109260)) (node (lf 8929206032956583854226) (lf 1135030259722092640) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 111055640854564) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 1008923977362178134) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 8265069178910537269288) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555767837) (lf 9002677715489687502856) (lf 53332555767837) (lf 53332555767837)) (node (lf 974943) (lf 8707773021182350671910) (lf 974943) (lf 974943))) (node (node (lf 990879889489084556) (lf 783705507516235792) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 8264961095818015064110) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 9395535884) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 1099005860212703280) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 878296495001272336) (lf 8707908148962381332554) (lf 4630814725)) (node (lf 101716168335497) (lf 109956263641112) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 1117002666804641864) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 101165002326036) (lf 16040911055) (lf 16040911055))) (node (node (lf 95117487743109) (lf 95668450983982) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189333009) (lf 9298113862040845713436) (lf 26941189333009) (lf 26941189333009)) (node (lf 117112149942421) (lf 1062930883168428052) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956283577) (lf 1044936275599491108) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3691192343) (lf 900799095143333904) (lf 3691192343) (lf 3691192343)) (node (lf 3825541145) (lf 6715398563727063498796) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 8117315064743311228936) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 7453367404769078444074) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826971) (lf 8043681215233716191248) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 927837188266770478) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911047) (lf 76969840869388) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 127555295051826) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 94568939094040) (lf 11208351879) (lf 11208351879)) (node (lf 129205167038635) (lf 1117009263874179096) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302231057) (lf 1135026961187029068) (lf 5302231057) (lf 5302231057)) (node (lf 16577880275) (lf 111060607123476) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 1116999922454822970) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 8264916056523206393896) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 13154115652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980598971) (lf 13556596772) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 9297861653864642740240) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 837764096207568940) (lf 102816283967642) (lf 102816283967642)) (node (lf 12987084341976450695200) (lf 9002812823478508863496) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244301) (lf 12348489776) (lf 3244301) (lf 3244301))) (node (node (lf 303139) (lf 9150539902853831098384) (lf 303139) (lf 303139)) (node (lf 4899528713) (lf 8265042165009354391606) (lf 4899528713) (lf 4899528713)) (node (lf 128108608430249) (lf 107761535320076) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424597) (lf 111063023042616) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110512261111941) (lf 927848736091652124) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403964941) (lf 8264898035527627112476) (lf 59926403964941) (lf 59926403964941)) (node (lf 7584096273) (lf 963886876006727764) (lf 7584096273) (lf 7584096273)) (node (lf 136905641205973) (lf 11140382756) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88520417976457) (lf 119859854393420) (lf 88520417976457) (lf 88520417976457)) (node (lf 4094107669) (lf 9150404808059149271080) (lf 4094107669) (lf 4094107669)) (node (lf 8191345281055680184474) (lf 1062977062656868447) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 11140464678) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569877) (lf 774698305845559312) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 927836088755142700) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 127552476479496) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 1098986069003108400) (lf 3440927) (lf 3440927))) (node (node (lf 100617059377319) (lf 1008892084880637976) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979623499) (lf 900822185156345914) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846266603) (lf 81367081975828) (lf 16846266603) (lf 16846266603)) (node (lf 3211625) (lf 1098986069003108412) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90119) (lf 3195245) (lf 15570108476) (lf 90119)) (node (lf 127005875298439) (lf 819747494782369816) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291179273090748661770) (lf 102262098198586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 9932406804) (lf 16846250187) (lf 16846250187))) (node (node (lf 900812294115631238) (lf 1116982328255512604) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 59927477755949) (lf 7822194192156302082076) (lf 59927477755949) (lf 59927477755949)) (node (lf 63228026216531) (lf 1135023662652325972) (lf 63228026216531) (lf 63228026216531)) (node (lf 1117027414004498644) (lf 93461709930532) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 87970662154376) (lf 138551552344140) (lf 87970662154376) (lf 87970662154376)) (node (lf 4093943829) (lf 7600959370658021179432) (lf 4093943829) (lf 4093943829)) (node (lf 53332555817045) (lf 630578718649188360) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224653533) (lf 101166210285606) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280076) (lf 8264916043329066860560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2097312) (lf 9298113870836938735660) (lf 2097312) (lf 2097312)) (node (lf 1925283) (lf 9003074032256896827400) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 1062960569982206000) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 8707908145663846449220) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 95662612267032) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 927851481917931592) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104127590573) (lf 6789203541226405904404) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740957921293) (lf 963864889196724268) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 981870486714155036) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 1044909887320743944) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 134148203610148) (lf 2039929) (lf 2039929))) (node (node (lf 5704458261) (lf 123158389456992) (lf 5704458261) (lf 5704458261)) (node (lf 828762948696850582) (lf 9298113868637915480104) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51132995575837) (lf 74770817515528) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105567) (lf 9003056034351061729318) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 7822239221555506102288) (lf 778273) (lf 778273)) (node (lf 97926681115943859833552900) (lf 7822320302841473335342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 7231871351402665394188) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 11945869362) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 89619861962768) (lf 134155183489116) (lf 13221601413)) (node (lf 127555698237606) (lf 113254932774936) (lf 127555698237606) (lf 127555698237606)) (node (lf 113813078204559) (lf 113257214492748) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695729) (lf 9932603412) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 774698310208405636) (lf 1116988376039227438) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672337) (lf 9150593952646429409308) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704470204565) (lf 828753597277077542) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315284664) (lf 111055640952868) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159239) (lf 79172353589264) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 7895990184446622285868) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232471708) (lf 74770817613832) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249018081) (lf 134151828045866) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830097) (lf 927820693310636048) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 8265105211006091182126) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1044912086343614476) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 12348522552) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7305658333200028598407) (lf 13086851096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913990596238000266) (lf 123152819290136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510206993) (lf 138546787516492) (lf 6510206993) (lf 6510206993)) (node (lf 9224480056519836713138) (lf 134150351650836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 927851487487967304) (lf 1187857) (lf 1187857)) (node (lf 1089973376418857106) (lf 7379481348182792060968) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278219) (lf 1044943972181205062) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 14764703780) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 7600815242275805528080) (lf 10537361547) (lf 10537361547)) (node (lf 4094124077) (lf 900814490990870572) (lf 4094124077) (lf 4094124077)) (node (lf 140752589668512) (lf 8707691939896383438856) (lf 140752589668512) (lf 140752589668512)) (node (lf 3408153) (lf 107756703416368) (lf 3408153) (lf 3408153))) (node (node (lf 1466531) (lf 981863891120898064) (lf 1466531) (lf 1466531)) (node (lf 7047028745) (lf 100063074943030) (lf 7047028745) (lf 7047028745)) (node (lf 1117020816129425608) (lf 8117477196528920117260) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539287) (lf 127555697705016) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 108864805060676) (lf 1204357)) (node (lf 8486322021408760414342) (lf 92366493253656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314768011) (lf 927843785336537146) (lf 129207314768011) (lf 129207314768011)) (node (lf 1941613) (lf 747678906030800916) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 900827139132686376) (lf 5033271307) (lf 5033271307)) (node (lf 59926403915789) (lf 7822203199355556839452) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211795902611) (lf 9298167937122211463254) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 11408850980) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 113262784806990) (lf 10403094675) (lf 10403094675)) (node (lf 11363716799950966112276) (lf 9298059825442386935848) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 51133398294605) (lf 666607514057605128) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153060609606910172) (lf 1062940778772791334) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506572230797) (lf 6715398548333900709904) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 9150593961442522431532) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 747674506507878412) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 14764703792) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 129755660517446) (lf 2483101701)) (node (lf 31338833158153) (lf 100060658843672) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315497029) (lf 9298113886230101524552) (lf 7315497029) (lf 7315497029)) (node (lf 138554371817644) (lf 97866467393556) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 81000834017453136398098442) (lf 94568939651116) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130853629149350) (lf 1134992876326453276) (lf 130853629149350) (lf 130853629149350)) (node (lf 64327672045637) (lf 9396019212) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872496543863466164280) (lf 990889780730806308) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117108525670533) (lf 136350381572208) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107986125593821334) (lf 8265123222106065813544) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103322218715) (lf 1044909887320260616) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 990885382684278826) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 7379535378184181071888) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 954873085387358340) (lf 954858784151928878) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274567) (lf 765688905688498188) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 1098976173398392882) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 1008913528579162128) (lf 8707908158857985982556) (lf 2617319431)) (node (lf 32438747504683) (lf 136347495530520) (lf 32438747504683) (lf 32438747504683)) (node (lf 999912930287337614) (lf 116555749425228) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991999184944) (lf 7453367392674450538516) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1171471) (lf 1008913531129298998) (lf 1171471) (lf 1171471)) (node (lf 91882494582086001678942224) (lf 9298275991627431346204) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1098995421161226388) (lf 107758515421232) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 129749620326436) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 7379400270195359711248) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 7379517379178834346028) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 1044909887320358920) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 11945787440) (lf 3219847) (lf 3219847))) (node (node (lf 6509830161) (lf 79172354015248) (lf 6509830161) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 9150593962542034059310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500509225) (lf 7305739392490930634764) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293515) (lf 7453367412465659838520) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79791760605864921497911300) (lf 136350381572120) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538393350187) (lf 138546787516440) (lf 33538393350187) (lf 33538393350187)) (node (lf 5167980561) (lf 8265105228598277226574) (lf 5167980561) (lf 5167980561)) (node (lf 8121131093) (lf 9003056024455457079316) (lf 8121131093) (lf 8121131093))) (node (node (lf 26939175837705) (lf 981894683016511560) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094058533) (lf 783718701655769128) (lf 4094058533) (lf 4094058533)) (node (lf 121510733439179) (lf 1062960569982378058) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 1098999263142838308) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111123) (lf 756683909751963664) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 981879282807177260) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 107761266884616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 129749620326448) (lf 3375389) (lf 3375389))) (node (node (lf 88255274378863047984037892) (lf 9298167898639304491024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595131529) (lf 927841586313281590) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129196200) (lf 129751768203276) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3408225) (lf 9003002001051137835064) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 8707773037675025088580) (lf 1204359)) (node (lf 31338833174565) (lf 900814488306286616) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 927851479636213832) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722466349) (lf 81367887380500) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476770955) (lf 1116985077504344104) (lf 11476770955) (lf 11476770955)) (node (lf 11611226252) (lf 837755297698627612) (lf 11611226252) (lf 11611226252)) (node (lf 133605092909203) (lf 9150593986731289870426) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 101158828245028) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 1008922877850550356) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 1116985074618302504) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 666607515668217864) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 8707745999584586399782) (lf 1056863) (lf 1056863))) (node (node (lf 720662262378037388) (lf 7822203192758487072784) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630403) (lf 9298276000423524368428) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 76969840771084) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 1044956066809086000) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 734172510832263184) (lf 129755928952906) (lf 4630618117)) (node (lf 57728186064937) (lf 102259682131992) (lf 57728186064937) (lf 57728186064937)) (node (lf 7315496973) (lf 1008916275210747976) (lf 7315496973) (lf 7315496973)) (node (lf 7584210991) (lf 828743699323617300) (lf 7584210991) (lf 7584210991))) (node (node (lf 95117487743115) (lf 819750800632234030) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189365801) (lf 8265096193911231774748) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330785989) (lf 882786897200971796) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554745) (lf 101159096746020) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 116558232961156) (lf 774698303697911824) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120639543) (lf 1116985074618597416) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766813) (lf 747672308961034248) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 882798990016872490) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826977) (lf 837748703044780048) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 1135002771931103278) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 93467883945996) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 111062620389426) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 1134996725959720976) (lf 10134560903) (lf 10134560903)) (node (lf 96218878664843) (lf 1117005965339246616) (lf 96218878664843) (lf 96218878664843)) (node (lf 5302231113) (lf 117655261069388) (lf 5302231113) (lf 5302231113)) (node (lf 16846332147) (lf 9002893894868871446548) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745239183) (lf 1008908582051905594) (lf 11745239183) (lf 11745239183)) (node (lf 3691405331) (lf 774711499985092648) (lf 3691405331) (lf 3691405331)) (node (lf 135804116164807) (lf 120952655151164) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 1044942872669356068) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428896601853558792) (lf 8264843985735028801552) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550600218) (lf 819749697698054188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 97865662087176) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 882806686598234160) (lf 3211529) (lf 3211529))) (node (node (lf 1319057) (lf 927820695592353808) (lf 1319057) (lf 1319057)) (node (lf 57729259987013) (lf 9298276001523035996206) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205353373736) (lf 9395732492) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293521) (lf 8560172056890246201400) (lf 3293521) (lf 3293521)))) (node (node (node (lf 110512261111943) (lf 819744752848519196) (lf 110512261111943) (lf 110512261111943)) (node (lf 24741897609229) (lf 756690504405811228) (lf 24741897609229) (lf 24741897609229)) (node (lf 7584096329) (lf 9298167932724164952142) (lf 7584096329) (lf 7584096329)) (node (lf 139104664576213) (lf 91263491948580) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3288473609) (lf 113262784528460) (lf 3288473609) (lf 3288473609)) (node (lf 7852154917) (lf 7896026211044618059816) (lf 7852154917) (lf 7852154917)) (node (lf 138003407855819) (lf 15838576735) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 91263492030502) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 6715389541134645952528) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 1135001672419475500) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 108860778528776) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 990899676335603760) (lf 3522845) (lf 3522845))) (node (node (lf 56628540153895) (lf 774704900767711256) (lf 56628540153895) (lf 56628540153895)) (node (lf 127556839325832) (lf 1008906379606097974) (lf 127556839325832) (lf 127556839325832)) (node (lf 7315742763) (lf 8707908114877520871436) (lf 7315742763) (lf 7315742763)) (node (lf 3162467) (lf 909834881834975292) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 129755526299716) (lf 1335435)) (node (lf 26940786663433) (lf 1008900880973791256) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167996941) (lf 109958679593032) (lf 5167996941) (lf 5167996941)) (node (lf 110016824881924623630434348) (lf 990873288056373268) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13624369291) (lf 900814494413422636) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 900805694897848348) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 9298276029010826690656) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 393252) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1008926174237950042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 927833889731887144) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057741) (lf 747672307484622856) (lf 68725987057741) (lf 68725987057741)) (node (lf 115457138689183988937637950) (lf 120957419880486) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990878240020267148) (lf 9150368766067990708240) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412161093) (lf 819750797209681966) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1044912086343516172) (lf 6778560549) (lf 6778560549)) (node (lf 3326257) (lf 828760191998033970) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9463472261) (lf 783715955024183312) (lf 120960372670546) (lf 9463472261)) (node (lf 128105521160359) (lf 927851479636181016) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625468941) (lf 1135017065582559304) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911023) (lf 8117396136133673811988) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293082253) (lf 963865988708352046) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695688745) (lf 8265105201110486532124) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470319253) (lf 111057050353700) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641238713) (lf 1062950674377408548) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838675991) (lf 79169937670160) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 7379481350381815316524) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 8560036922513145774088) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969249) (lf 107763548586026) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 8265042144118633463824) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 8265096203806836424750) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911015) (lf 882782497342357516) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 129754318340146) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 107213926793240) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 1135023662652096536) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510207049) (lf 123152819290188) (lf 6510207049) (lf 6510207049)) (node (lf 16577880243) (lf 115458653700116) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 1135009371618508858) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 774711502401011752) (lf 133603213598867) (lf 133603213598867)) (node (lf 999917328870719638) (lf 990899676537126980) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 1044946171204288548) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 6346436645261274316816) (lf 3959660571) (lf 3959660571)) (node (lf 137451504287914) (lf 9150422824656682041388) (lf 137451504287914) (lf 137451504287914)) (node (lf 140752589668572) (lf 828737102253850632) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293453) (lf 990893079265738800) (lf 3293453) (lf 3293453))) (node (node (lf 319523) (lf 9298113855443775946768) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 900819988549009462) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 8117450174931155845132) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539285) (lf 115461069619256) (lf 3539285) (lf 3539285)))) (node (node (node (lf 110512261177481) (lf 954870333855924252) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538393350181) (lf 756690506821730332) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716473472877428808) (lf 8265123246295321624660) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 139104664461525) (lf 990883183660941348) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 720655664502898824) (lf 123156241842252) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852236857) (lf 837761894768394280) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029675162) (lf 5460866824533992112136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 990883183661023270) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569869) (lf 7600833256674315042832) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248493729) (lf 8043735273822407524396) (lf 17248493729) (lf 17248493729)) (node (lf 1892547) (lf 129751499767816) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 13288128560) (lf 3490079) (lf 3490079))) (node (node (lf 96218610196615) (lf 85769423388696) (lf 96218610196615) (lf 96218610196615)) (node (lf 50032947060747) (lf 8265042167208377647162) (lf 50032947060747) (lf 50032947060747)) (node (lf 15906726091) (lf 801722100888141844) (lf 15906726091) (lf 15906726091)) (node (lf 3228009) (lf 13288128572) (lf 3228009) (lf 3228009)))))))
set_option maxRecDepth 524288 in
private def p29151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188e0f186228f9f01243e75179808245140985177820a01741065175807e02028b9c1d7071145c60aa916f8fe21da640c8768a2db082410785bf05611dee3bd81aea2d7168c2f491698afa1a0a3f2c7f30fc91e9e40c87a6a2cf16a41da42ab8e660aac0e0516580ca17141e8516381be036c0135161a1e245621d2c38d0749158e29c8562a1e711c48794e1f9c3e3dac0bc8dc4a2bf457c25684a91ca1457e72f84b32031126e1cd849a8feb1cf428e915903921fd40c287778f6e1dda8aec6dd06bd17b62dd85ec9b53384c78581791b51456e3f888179032205a8acc54b039214742ae5157817e067a8aac5bb0bd1454e02c80410101126e332849aa2a30e6c1ca84cea29f155c34f83c309c53e367be8e2509563e3224dc11d093545361cc860b0b19452e02c8080a293004c00d8080a28f44fc8a05145802e02028a1cee509463b528a0c059041d44fe2e185bf0e650a4614382911b2544f61cd8113093544ee36e8360a2731d141c251378736126a3acc8010fd61d6289ac1e30b76082a152c0d1054944ce36e8362a26305a40ce512f8c160284133512d8e6a19b437b512b83a202fc081512983a60e02893c2af224b18fc31d858c9beb37d480e83df201d37d61f283d9205937a619a8337149d379e6f38de91bbe108c6fa4de99bce37a42108de29bd3109c6f3cde91bce10e46ed5123a24635140788dbaa24703d407b8d04a2431ca439086caa23f316c633850b18bd447621484252049094e0f0809104a51efe3f587be8ec71ed43b1507d8b8a41f2396c72b0e5a0ef4226511b8252061288cc5a10b761b5a86ac74b21a9445e3a2870e901b208c412880ca22b035c08151138e8a0e1a888c1d7070d1c4e05f80b90e260174013510f871a10bc2cb83a2a21b1b5c3a08732a2170e5c2ac855707a144260ec90ec8acf1d2c2b351078d721b043995105a20a185430b8c62a20b2dc43098b908acf154c0ed8566a207036408051018b1a19cc314431986f60c6287fc031074543f61cb805f01c60f4287dc31d20f943e604c8412a1ef05ac0b38412a1eb155c319802702ca0702879c47d08ca271a878c7ef0ee320943b846d78db21b5c2c650ef83ae43b606b8104819b180c32140c981920034066420d83c60832875c099082941f60f1907ca1d31d241a38388a1cf168c35f85e8a1cb0e5c0eb810500be03641e8410783ae041a228c55901c61142871c099082d438636f849109fd437e2d085ff0c5943760eb8104a1b7011482a80268dab1b540b18354a1b3154c29d8562a1af01241d850d583b60e22869c665023a0b92868c0d7219f075c07f41a18caa163434a8686833f067c0d881a0a19b16cc02983baa1970864864c1ef218f01bc862c7830eaf207c3ab50c3808a04c2366c6cd1fce168c858475383b21d2c84646cd8ea63aea364c6cd0e461b22860c26b019542fe4048784a17b1f844188764a17708cc0f750b9805610dc07880aca16f1d343dc50b58c8a1742859c3a30c4242be3de8809902220223a9d0af0b4e3fa43a98ebb0b563f4c01e858f21663aec2d38fe9051a3f1a859c1ef045a3d723a9c7870ea61efc75d85ab1fa600f41c6858f216610bc1d150b38b563f4c2d190aaa1633aec857cfeb06123f1a856c6a302960caa855c3e11fcd42a61ea8fda8f931f2440e87b8a14f00540068082a14b1a8c0a584e0a14707240d7855d0ef220c43f650a1861a3faa84fc7c9103a1d6a84ec6b50d761cca84dc0470761426609f868d212f056484ac6b121271dac3f9881aa12306d40d982b30e5e0cb2847c37b027a1a3c18d86b102771e8c4188812826b1b6c27f40898276003c09a40878112002c043508d8aa6159a844c3992111188e2dd823f06420184107461f8c4615ac30f508ba0aa04c2844c60b01421052841c56d0ba14156087810d03811e2e841878a88a319042284713831a064405c81c1021a4152388c7110e421c4a82ac1e3018a009c0c6819120a941be0f3906ea10f156422847c3903a1f223a6c74d0f85421600280010b6207e2841c81d0ff51f3e1ca87ce8f2320743c847c58f8a1f2a3fec005000617dc128474f8e9e1ff23e2c74f0f891f3e2d584c707691e4e3a987ce8f1b1e3440f8792a10320743c54633828a0524013462f8c6615cc317507f828e050c013507d80ca083a83dc1d3070d41e63d68831104141de08882e48d1701cc03c80268d0b1a2c2ba8684a0eb41cc6d7828f1e6141ce141828104da36e2838ceeb1d3e0a246ce506f8222196c1725067836606e40ce4fa382ce05ac20b4f9f82d2059c8334eab836a06ec0ce41ef83ba07ba16ec1e30afa0b7410842e985d23e7c7558ed105d63eba174cfa305fe0ba417d8eb4a0cb419417f82fb1d4d41b6390816906c13aae17683031d5541ae74c82f71e9941a627388fc9f3f3e8c7cf50678222009c2c482e69f473e8c17983091d513e8e76082ef1f45419674b83091ec93e7e75b8f9f05ee3f3282fd05f20b24184831cc1d08fa26e2830c47708c2311282fd05f18be273c23c8c1ea0bf416c82ecc3708e6270282dc46b08de115c4ea505988da11c422d8c24a0af017482ac0610381414e02383b49d0f011409c4d899d0e414c015802f1b11414e7438d0f006a33fa743c02d006600e4680427b84f60a1c1468e86a0a341446f7843b2089414621e84391bd5) (ReplayFast.packedGroup 6 0x48f464d49d993b2326c4f8846718f127664ec847d08d231d24ecc9ed08ca2762926c64101c6114a922d2451725492e74c8dbd04ee3caa924c3eb07d20922907c141241d487e90f82e8a48f025c9205245971e11f44c5524380fe0412920c60104c948fe132809b012e040a4ddc45908e611ac4dd523d98ca116463c523b88e211dc6105237a46e27b44f8847113a148e60b4913aa46f48dc239847d18c948de64d847518c117c632d86868bdf17bc2b885f0a46b037c10182b286f300fc06140eb89161382074c15f06f2071c075818101d203bc3a8c7790ed20542075c7730ede1da43a880eb02a148ce2d38682a463013c0fd52118c824842917c74b21b148b609181c5030948ae36886f8a4531dac3d45195a32a062a900d2010309489e9138ac70a563182913c5230a3e2ab2912c0410105488e16a86d4a443146c0e68f9ea43f0444170521d8296138a7cfd17f1f3e1bda90dc2b303fe080c1a65219a2c60aca90bc72909fd48561cd839909f9484e16a8f4ca423038c159520f8d220c62906c451225e423a905c017026139ae33881291cd51d9e3b38180a41305bc0e052078eea0612902c501240706ec84351f9868a0e24391872523f148063ba87b2905b057c369882d030d47fe3b48778a3fb1ddc37b51fb837614028fcc1fd056606fc19651f7891642928fac255211f038c84751f3815a1d843e051f18e9e1eea8f7c04722cd47b60208831004d47ae4188080a3d33e7c8bf51e7837604128f2c043075d478e3059086a3c317041e751df8782113a8e1c1c9024a470c8ac51dd822204da8edc57323b3160c34351d384b6474a8ebc3bd07e146ce2b990e2a36346cc12a8387036206d48d851d5836a0e1a8e9c2db004d14f63a1853ca3a302ec87a51cf849a0d5e0af8356a39b01a40ac416782ca059c013435786de0d5a8e5c13d02b147260eb9112a38f05ac0ce51c582ca04b40cd51c3a2de056a8e0c7230e521c3a8dfc69b0e6546f637083610cbf197c39951bb8e9e1e0a8dcc6e506c546de32a8686a36b09548cb81bb226546ce12a87210e4a0d8c0dd9196a363465c8d7c72b06c50d5e3698356900f1d3c40351ad83e209228d5c7890f8146a612c860ca34f01e405e8106a34b41fc19651a380fe041a8d0c6e70a05467e05e80b7004d46760a084d4a3370114062519981ae465e12a82b0a32b1dcc3b481548ef71dc43bd482d8df21dde3bb882ca3270364082519181ae44aa8c7c3bf0b19463602c820ca317083419751898b7608328c3c1d5211946160b58500a30717141e74101837604028b6c3bd089d451e0928184a23b0ef4229872f09c5446606b82b08a7b14f4851510180aa020287fc0990195432e2178dbe8ecf1dc43b350b383b24232851c1d50ac9423e32082b09f1b457c7c64f9f8fee1fba419c1d3071120c602a805703810026004877c905f16842f44825802a0202411c5a122a9207e1de84e2903b148c8bf4819823a19941734713808a1c4a408c5a72201203e2a590a28ff30e3485947f383c645b23f5c1e3228d1ede01790ca8f6b457c810455d8e7a15722b1c33b211d154e0f38f9e8913154c2b1440b88564472148c28d05210a961be82a48777078c88c4251871a43fa0f0c1e104a10e461c8840a871f0e3c1dd431b86f60c6a0fdc1df03f507e60ef81f8880f0e44203431786f60c5a18ac37b06290e8e1c683a287430e341d043a7871a0e9a1dcc38f07710e4e1c984888f571edc3d5476d8f6e1db20d7c7f3035d1dd63f987748ed71fcc3b5479f8f6a1e7a3c4c7b50f111d863da876080131fac00447d78fd61f5a3afc7eb0ebd1e5e40787968fbb20643ee47a190321e823f1c8190fc51fde41288228f5f20943d7477f90621dfa3a8c8310ea11fa641887e88fc320c43f047ad90621eb23d1c8310f451f5640887d48f9b20443e6479d90221e723aec8110eb91f4e40f87d28adf20742b7471f90661c7a3bfc82f0e3d15be3fb856e8efb1fe42b741af8efe06ba3bcc77d035d1d463bc81ae80131d4400451818092130c1da435386f20d4a1aac37906a90d5e1bc835689db153427644d38a9e134a26ac54f09a941862369060880b0e44202440987221022201c391080545fe2a5855ca2cf0e548b341358aaa04d28a0c1e32281414e1ca9052a29b07948a650fb8b8a43ea129c5f904a544560eb9114a1ef0e6487b50f9873243e2871c39921c543660ea90d88dab0de436a50eb873243aa866c38f2199435e1ca90d6a1370e5484d50e18aaa438222ac55908a9098e0f2826284cb0794132517d8732414a1d9c39507650ec61ca83b089f7155427d43af872a0eba1dac39507690eb61ca83ac88270e6420944118732104283bc1e720ed113e2ac844e889b156422644538ab2114a24cc39b0931083e0f1820e8417078c105421183c60842133c1e504cd0b860f382e085cb079c172449f8736127a104c1e304110f3e1cb83ce89cb155c27244e38aae138a270c55709c10b8e0f382e285cf079c173426983ca09a21e8c39707a10f361cb83cc87970e5c1e544158732105220bc399082d12761cd849c89bb155c26e44df8aae137a281c5550a0513fe2aa84fe89fb155427e45018aaa14027d1c3991f4515862a985608abf154c2af45658aa615928b2c39722c944be0f2912ea2f7074c88950a58aae4292869c1e721a5)) (q (ReplayFast.packedGroup 6 0x3ec87a53a389de105a9d0c58b0b1218cc01383c509c54e7e82a8138a43b1a8c90e539d8b6a16dc399529f8b4a4a7a9cdc5a521354e5629a9394a7331a3c18c5397812e024c158539589164e4e0b584fe83ab07542b053918afe15dc2f3538fa71e0f8c1ee900ea71f35dc1ea8d6ea4d717ec2d0858ca0b716f41e64fb580be0702737d05b1cde27342318c449cdf11e422f89c69beb37d423c847708d6273a6facdf513d611b44e64df588f611bc62f423b846a08ec9354d799af238bc1778e069af30c1c1788eac9ae3074406a81c09adb37d46b68d7907b635c26b6cdf51af235b272dc5b103f138b671682f705ea396a716ce2d061a3ed2718ce6f1f8a0c347184e6f85ee0bd47374d7987c20f546bc538d8cbe0b9a2acc55901b20702646c54b0a9e323255dca01024e2aea9c5cd2b1aae0bbc6b4430f85aa0c3a9c4c6390b194e1e3959086a70b1d0436146d582be0da439e81c90a1a45fc3f887ed0fde205c3d687710d661b5417c8184a413155490453838392061a9c0c41d0886311a24fc659093d4dfe32d9312a6fb196c34152f7851e4bda58dcb1b16421194591537b88b62c729bcc23d228118c62c185750c614dde04b8264a6eb16a484d52f38b2a08b49794c878cde321a9b9c01d02714dc600e8130a6df0c7410447b7809e1eda963d2c703dd4db60888130a6d700d42ca8281045a07ba9b4c44326a14d9e3939365836e0e1a9b1c041228a04da9b0c3e504a142ee2ca90baa6bf1804133535d8cb6131498544d58eca1f8426a535b80b202129acc04922cd4d5e08882e6a6ab0c74837535382ee04c29a8c0530b660ee28b8c13f039a1ce48b8917ea69f0d0c84c52e58ae24b929a6c5a923014d2e21283a6a693196c173534788b211945265345948e11c452a5343807a46ac1d3534186220d32208c5ff08214cfe39c86faa67b1b9c0ba8362a677159c53e53398a3e1ab48ad917ea66f078c123518380ca460a99ac54b0a3619ac2ae915b0d5947c68f885d0a59708e496541018362040216ec31d05ba0b9297cc08f08524be2999c7af06a94cc699882f705f2343a998cd15061a348a997c5b907994cb636d84faa657180431653298afa083a993c5ff08294c962bd820ca647182c20b52f78b224bdc990d1bb03dd4c7e11c8ea68a8315040b58546a63b05ac28150b98ebe42e2964c5f50c8a4b22215c08f0bea10aa98dc5af07be01441dc5319863a083a98bc6dd0e1548c62d89230a62b16bc1ef85d2a16b0f9c85a442b8856101a989c31d05c94c4604f80a106c54956351925487970f2c1e8805b07f14c3e022813903ef007406541f5842a07ba0efc01d018d00260ef81f503ee0022986c03f01954c2e38485a70d11188621185f50c414a8e2d392a2a613160c3405307a10207e2982c5f70c394c0e00a80c6a6030b8497fc00f003a031297ec5a10bcd4bee14781eea5f3139c20450bfa17e187297bc5af0c8a4bda97ac5af25e94bde1ed85d0a5eb0f6c979c64b0ba14bc62d785d0a5df1d6c3e184068f8b1f1420352ed8cb244da975c4c7026d4ba60ca80c4a5cf0a7414b860104d14b962bd86308ef31e9c3bc52e38af618a2970c13f20264b7e8498154a5bb17fc87552db8b4e1c2434052d98afa082a96bc5830d054b560058017026d4b4e17182e10afa4b4600b8210a59f023405652cd8c16028413452cb8c8e1742964c41d0c394b1e8dd85d0a58b17e420350c5a18a07ba4ddc9bb20b6309422e89bea58717140328210a58317fc87152bf802a031295ec5a523014aee27790e2a573016c1e752b78b56130482952b58bfe18a2959c04307614ac62d290528c37202430d52af8b22191c30e52ad8cb60b8a955c01d026d1d763ae8784a553168c34352a7832a3a1a952c7090d094a8e32c87090d110e3e1ef85af00a20e3a950c041097e044c09b529f80860fbc1d8529d8b564a6e02183b4a533016410451aba35607ba94bc1e503c60aba331c49709c9197e331865e862f1a3c16a8337062d4a5636986f8a52716ac84d52918cee19fc892420185620acc12c82010b194a3e0dc8502a31f421c229840d231d4a36346813f09a94a2e0ba86e709fd3e7e39c8f9ea5131d1c363528781a6035401352858a761d1c851528382be1b4c1aa528183b6158293fc6a1065d49f63a3908ca4f71a440a0831aa4f3075c934c34b24d149de15992758e4a41ea939c37706de2d72938c523030d1ec63d387b0a4df14ac416526d8c26282a935c22f1d4549a63a48388905b0dbc4164d659aca49a475e822b1ec149a611c82331d2d35966a28d65045a3492933c63309c5436e04b81e521b5499604b80caa4b31a3c19d86aaa20b49648828b8ca4c718cc2705261867604f4347831aa4bf497c14782891d45497e6e382831b3d497692e8dbb0506365292ec28f05123a5a6eacdd505023afa92dcef11f360a046fb5259a20a327430c8c5ea0e341c492bd257051e0a0c6e152579f260a046f752558296139281dc1cd02b1404e34686ac8237379c2059013087a40ea08bc11b022e0702929d0371bde109480f4b978c2e184c5cb4ac38a3e14842848ac2a4a3122c26e47e98a3e148428c8abc8fbf1cfc8e147db80160054065476d81ce0322276c4b50fb61f7c3f4876d09da06a40a9524f82d2070291ec16906c5472e03691caa3c7099431c91e298f3) (ReplayFast.packedGroup 6 0xf5c81754298ace2e3279dc27f050609b479d54278ace11e45c65425967a2d342b18936a83b50745b1846912f54cc639587250e1d1ff62fb87fd0c39201601e93308c37186c3c247fd900a202c3c887890ffa07baa0ec47b08c225faa0dc725070d3ef673182f51f7937b68248ded087a4072998d1ab276534762328adc905700d4001875d8eba07ba3b9cd7f203e0f6481741518246054237dd3311a3a0bd46ae415b82b6346a0d2c45916e5068e0d2818b8e4a44420c4c6fb0312068c0c546fb8cda1cdc3b98775102e20ac89686fb0e32506a9d0c03903dd069605993e7283a08540d2828320e60a049d08dac834b06944c48ad10c822df42b3942388ce2e320d2d41d15a219040d254218a0a4a020d2c5672831056e17a8d5882af056c0d281568feb04a43fa541f83520612a0ecad10c823764a098ade9bb309fc14182811bb1506e32386aaa8330b141648987282f11944bf54158cda048c725541392be11a456c53e78e4a41ec0644ad1a7ce2b4456f8989057a2d2aa08d16521fa0ab2a07c3cd01be0ab2a06d0a720be1904132540b92760b1ca00540982da1a2aa03c237043a3a024d6cbd3057227c249dc9ad06820cdc49d49ad935a0cd44a45405941e500e1a08b36a80350041a08337146550065fd833514d94ffe4b7896727fb11944b653f7963e4fdc5984da180c2083a6c8cd911b414fee2969280a7f3206419753e7a7ce0b1c15d82c512c12b9e15d82c515cd4fde22c8b14a7eb01941064d1f9a3e088469753cf80c24f3a9e8c6150c2e2c62155c72b0e621c9439786230555472e9e88d2aa12b3bac1398e8e9d231a3c84a91ca9b433a441388da0a76f036c9db478b8f1617426c8c28904e636429f9d3311a654fc64eb89eb27df11644e753ed8cde4fae0938e66a7d319b48094c878cda321a9f3d3e712de0adc4ce53e785720b0c57753e5928e0ae451553e38ed21e9c40b939902aa0be435653e18c96192473653df8e4a1cbc36550d9a1b22e0a9eec7350cda1ab29edc0f51b394f66006801501094f5e77482211cf94f5602c8057065d4f4e4c382c915b94f4610f8e7c95a32b4415f82c912e91e3650a82bf140507e63c681f8a79f0c841074ad192be0b0456853c99dd6191c77453bf926e0b0450a4b3d967a0b044bb4b3f92f60b0459f4d299a563b541ec8eda805b00b469453b7812e0ab29d2c47316e54c461a08a20a61f14fc0645273837e03fa3acc75900dd4656354904c969b262c1608b4c9dc700740614ec7838a4652762c32f06991fae392872f0d8502ce3f580b31dd52a1e0938a86816702cc2d18ee881671cac392870b1d8a3b22057c68f0d61000e0598003015d3b1614387250c924eda6d1c3ed00b64cba5aec46716f92b36571861315ad253606b82ac8fd71c941c185c70ae61fac7758647129a0a1c13993bd1d16025c1328641055242241248ec7274a4e04762498d81ae0744082494d8c8e171c5b98b5d1b4616ac56693bf131a09244a68eb3885e10dc6cc494d8e5600fc4a680972392031a6d1cb5d16e6171c2b9872b0e4a1c2c2d68b951d921bb4395841d086e3b8c6d19311008e43ac759894c96bb2dcc39292730b562d7456652738e561c9438592731d913ace320844923c526362ba85730ae21cac4c6831d05ca005c0b6821105520d8a5afc195261d2d769e78b5c929b0d8c91e817101951fae392894d0c8e2d7c110823927921fac14382731cee4e8474547eb8ae615c476487eb0b5610bc20e84371cf234a47698eb31b314f3e1b493ae8fd71cac39887250e162e5493986ed1d0a34cc3f5898c96bf1cac39293c715be2c5438582870b562b362178ec2929b15cc39587251d9e25343258b5f162a4ef41378acd1d221c2c04b85ab04ca3b64320841921123b824a6cecf0e561c9411082391d064e84748826f12992b365668ecea79b00fc06353cb83a2065a9e4cb73058644444e753c795be2c5430c8b389d67463432090ea959b1c94566872520f63aca9e2c56d255d4f0e02d83cca78316c41f085d10ff6200484087bf210a0e8a5afcecf0e561c9456f822104723a0c4a6c94d16be19e43854acd86e60dc483d8acca3e347c41d153bf8e4a4ede9db8b94a77b4ef414382851b414ef66cb82891d9d4e862b9857127413ace163838703ae25cc1bb894a96bf15cc2b88d3100b2463498c82a9131a3acc748835116ba172c5af494d8ae615c43928d3100b24c644c6894ca777074407f53b98ace2b729dbc375275f41ec5455273a0f649ca9d0c2a9041a0054132498d8e560d7c1b082a9013a09923f5c31d0fd525361c3907b24e60b240eb894d12f20dbc4c65273951649cc5ca471383c61c4a100d1250401486e06f921a8ff3165c3fc53358d364e8297bc03525ed42d62c890b4a5971cd499a525f8b224b2a92dd25f24b549c60e49270a4431ce491051cb8396472a735c5291cd54eb69d793aca4d716d493552fb806a4bea9a5c037269518862cb8620a5931644964455d8a9615729dac73d0ac54ece2cf93b2a54712e495150bb805e42ea918c2272461198e34d8662a5070dbc94144898e861222923c295248d4ece01e83a2a76306c40dd8102a75f0af415c8888a75b20e415b883aa6c3164c9b053ab808e43fa9d4cd65045208dc69753a79622119c58953a58af215dc2b8803f00b6032c06383d101fa))) (q (q (ReplayFast.packedGroup 6 0x19040d28b7ca8c342cc5c6545f827a0cec347945296bb159c4568b8d0c822d72a2ec0130042032a9cfc731273d516e0ed9268892312449c954599bc243ac80a48ad8ace22b2a2bc07f221151567f48fd3087a374a269c81709a619a48095453824e19bc8f4544f87360e5c26e544b82960cbc852944983ce0e6c332858c915b1904456944908c22deaa24c477115947e61a5838296c70d2c5b15091868a47e40fe909096c71c9439785e50d9522b632086b316c62d945bd8469115a261a5b1c46508fa2d8c4bf88ad80fe43ba42fc85d10be16323f1c8ab115a16323d3c03f0109134e34881410e561cbc3f187a709a5511e1858eeca8830be475654279fce08b475d540b88ae2dca9ebc6750d85483e10a8e069e4307940f1894c943b3c849eb49f7950e287409489f69e4308b479044d389a6483c24182d30ccd3c8610a8f20a7a71964343533fa2f60222359c72522221aca825d33f20951ace2b393d28d5f1acc38a86aea7a71904a0593d2a83306cc1c3483d907a20ec2c654178d1a1ac2a09c48d09b9502e5ae94130592505a9e9d3d317194ea69d482351ac94fbe07281c0896b19c409484b4964f19bc3368b268e331fc43f788170fee1ab438c912c9883138ca1384dc985f31043378c2ea12b19bc6344f478a0606e42724a79824e29e279dcf3b2129093e1278f46a74b19b49d24d3f845a085469f53e596ca2d8c22c8b60a74f08ac77453a58e6a0b1a8bbd18d22ed0b1e28f81cd058d4cfe1168eeca0e720642674e818472087c1158e809b2341cc6c851858a6e46128f4d2df0d5938267048bb108ba2eea704c46708e62eb250dc03d03dd28560a5832e927308ac704478d8ab611cc9d342c7a3d24cfa059c725222202cc1638a2127ca19042b38a55128e119c53342c58f1a0b1415d8a04858f1c948888a15058e0aec05989390c82159c4a08465128928563929111016624dc1608a150c8211a450d51ad8246049c55c4a8782462a1a059c56701650b0e09e8769102e056411c80ae8167062c05985a10b4e1c9416193ef15a251042d08ad1235a50044d69449274a502c4d5813d283241eca2354198e7a073409181550ed21fc4a0c917ea8170ae42398bb2a35b2cf45a6943f066a50f43258069235a4ed29f7d40b0c82062c9f789eb18e6117462f54198a42273a9f7c18b0c82502ca0c93ef13ad50662338473188d502e3208725070e02cc2d385a128325104161818b0386074ca25944d058e502c4ab89ed135250ee091873b027a50ec0aa544d96f611a44c3544b831643caa0dc47d282d0b0e0c580b30b42169ca2782c315a20d14a25941b135b26b45c953a5a74a2622a24d4491719512e5a6941b86821b32161c0b30b42062c320941b28965064a29818b03a60b0ca268b5d03d20dc4764545392de51465988467163d512e1a281fd048d50660c594192887510c232944aa89f1c9439786c5868e1b125aecb5d13110b0e54582c312b151364f582c31719512e4b382c715b1510e4b682c715b94fce0e681cb12d9498639e8b368ecf057c3b34e318c9638c493094431de51bee37d93f29d130d141c14db19d1236541368db09d130a041388e88a89327ac15c8bcca88f256415c8a92a88b016c227544385f20c3475854418e4a1cbc1a586c4969b2d3415d82c7133d2cf659e82bb058e263a59fcb3f05760b1c4c8543fa87e0b1c1608b48a87f266c15d8986a87b04f439d903b2877192ca1cc76b103602ba6acd17b0c5d34be69782f71ab150de0918abaa86b06c427f5433890a134a142c27f050a3672a18c1d10ab150be169913aa17b42f40ac5427828a1272a12ce511cb20f5c731541d83720cbaa06c13d27314f9e09e81230ecd4c6e3fb8814a4c338c47044767838a1d9c0aa52578a661c328ffc5c9285d429e9db9277019540ce347833b0d613fbe1de86429c5b47fc0aa4dd9a0fe0cac6d6c11903811f1e230847716f51936849815881671c9488880b285a31bc43768fee85971e143ce82d083471c948b940b381664f9c92b81a30c9a02cc9f382cb13121f1c51081cb01ea36b46dcd0d5274a2e326d6ca2100d2178c198834506962d5c5c9813d0d1e36b42d683a9170619bc6f84dad972619a4a148d898e7a342e0ac90930d591f1e05981a327ce0b2c4c4864d0bc6092412581f106620d141a58a2116ae2e4c0e5813d24c21ea43b580f702b1193605981a327ce37641658989284e2d9a2c7c7850f3a0b32165d2570e4a193416583830c821f1c2f18213047a192422083d30b1e342c01a81ef0f021d3432580f51e4a25f49a8843120660fac81347c78882178c10985750b1e15c41258249068a0844005801707820b941fa83a91b5a04dc3e38d890f1207ba6d6c5ab075204dc37d8e31263638b2165c6490ae615c4321829f0426163c6f7803503de1e143ce80f50595342e3258df68ebf1c941c1464d8c9219343af8243048243542b98d0b283a190459f80f51b0711dc4c34d0b9b5a5074a0686411b722cfc150847b12e91d7e32685a50ebe03d44bd846d12f91d7e6858de307c603dc4bd464d8c92193485382130ae6163c3258df7006a07bc3c3875f1b06507407a846d0c824b3c1328f489b0703d44bd464d8c9209240f8824b06960d14325864d283a360c6fb864101de5092a17c73b0ac54c1e9838780a85b005c041542ba03e) (ReplayFast.packedGroup 6 0x26161e594a312ae27ac4d481230e7626121e5c3cb293d473601f80c4a2b3025c14c418586ea061260ac3751829446e22e8c72815f04f42b180af03e2206c8e6824883131c9483d911b0146062c392915903120e0c2b3838706620d14a5181c303623b1ca5c542f85822efa763d4bb158a2fdc091813d1d8e055438b8765091a1e8c609942f281952ee39d82c115223b1c5ce54b98e4a0e1c0e1856729460e0c19880a313d6255c4d4873b1d8f04f4091872b0e4a47a40aa86690eca1c343d18505281a0bcc763525786d2391a0c4c1890316446c2b394a28313446c0c591590682062c88d915924ae4bfc86181890ace2b1464e812327c62fdc1a28e3c8313028c2b382c115222f440c48bb0a9631a147334189824614ac0c452578316446c8ac856724ad52a60e294a78246525292bc0a3294627ac4ab89ef02460d040c4852b139906261ba8188a38717ec3145159a2b2159ca53511b8e4a0e0c1988345223652a4a5880f701da11f4239880f839e1c9483d873d0e562f9c555837b0d1e04f49df91c31b12203c6338c4f0cd2495c62d511ba962062c88d949f928e11c449f511b868a0cc4392907b0797073439e949f12b226ac4e783cb0a42446aa4fc471293d52de313858ca96b092c1238059283d36b66d68026a967062c91b54b18316156c91b54afa5fe430aa56c3bd243947363b591cca95700fc04154a988e611f4526548fa9520b04a4754a995222e749f18bd0a94f2f3c1608c9aa94b27bc4a289a927c6255a862c72b0e4a1c2a038d0c500e1528e5148a6705822512a50c1130991527e4d28b3d12a15276008801f0189526e1a088aca9330e240d9832ca76b192c9da52bf80164afa7a3c72b0e5e3d1aa4bc0b70ebd525616a86b2947f525451f8a40a92b11dc2308a52a9274724314546585aa148ca3254918b4e18a26d6c731022a36b2a47cac5193a4f8c5fb540982e25022839d34920e5523604e946ca91707346c454899bae40042128ff8a90f048c72354858b7a0f42249c4930a05520e20c8804a903196c1724abb81b2113a52eca5d157551fe22d8ab0892714042498546a8fb0354033547b8e560d84a36525f8b5e497aa3cc02f219151de028804f1e3151d624784e0a8e70d0438c4d77a8e60f9c1ed8d76a8e735f41ee902c9f7b192c32490489e873ef47744f1f9e860a8478f547183ae1562a37c33122e551b63028268a8d710bc402546983a202fc07f5467803a0b9a939c1b324e551862b89460a86f507c1244a5da86e04a452e4a5f8cde19b452f5267a89e499a8adc1b322b5519609186b2a8c70d841344bad88ca11c45d654618ae6190aa2fc52b0a2e3162a0fc72b0e621c94a0f54538c061052a1dc73112cf025404981c08f1b1e344b3845912c950e64b6845f12cd017e02f83cca83f44fc108504da09a0c0c77551e78362479aa05c10504920354108512d867644b294ac7350a3e45fa3afc1b30ebd41e683c9294a7c7048c0e287350cda47a29ebc0d924850616368851702c20612407c50d02c2203a9dfc13d0d1e073433680f71b114ebe1a09452a7131a3409f92dfa5be1ac293dc057029945662b389ec89a749d4392911109a544b639a912c89a703bc05984d3019241c2896c1c5024a375633591e8930b04f44c24b638a724a0251fc465147d2d2e2ad905e916309cc7454715a4ba3752248c53509210f2e09e868f27c50c6e1e583f0854707cc93d41a5808a032a077c0ef225a49e415181a516ce0c6c45888af01de02cc392872f28162df431e86390bd64f5c2c641a5831603bc0d28b6315a10c6e1518a21170644b40d282a3169603bc392917324f20cc41a38adf16ae07cca30813d024e07340aa87650ed21e8c3f8831b0e2a45649d7512d81de069439291f915a104ee09d80ae96ff078c1224b79845634ea3bbc57d0b06190a1fdcb7916da0fec5bf4185830a1ddc89640ef8ace03ba8f4c13d0d1e47a2965c1b309c14a0e29990e0a4030cac1948147041903be0c580ee915b1ce409188aca2b706fc082511b8fe245fa3afc1bf020503be07782a3172512361b480e881df03bc1518b8c81df03bc3af4183891a1382077d27501de060a863c1b1070d060e1518a2081df0a8c54583310e7a048c8638345223607348bf87f10fde1da43b8815702aa06a409e818301de25da88dc2a30a422dca863c1a515a11c6639a81c90e312d760af836922352d368b7917e8547062c1514b47839a4b2a59fc12523d12cf60e6943a930b50e40aa48ad8a4622b24c1c5fb0c5525fe0f181e7065125d68ad86ae8e330dd438c48ad838a45fc3f887ef0ed21dc4a0f81548e33148c336871922fd20f62da85e88d674a0c1b7815f240118d62da85e689d300bc86390ba89a717ec31642a3834a1c9456891f90d6606949df8635169a1cec2b3943f107a152c0e6898312fe1a3409f88ad167a0dec19d84d30e3e192c23e87f10ac602bc4ba917f10360a8c28281af02ba13a48708984930706942b3883d0afa160c321943f0d661cbc23b8b3f077a504a4bfcb470582260a41ec1a5016650fc232847d107a25fa5a2c63d27111ace0d2872515a247e4359483d8c7a18e441e46b38ace06949df81a5169a1acca1f873b039a22b4a2f8b3c915b06943928e8915a11ace5a282c11301069635988ad16ba19045be81a5171a515ca058b66834b)) (q (ReplayFast.packedGroup 6 0x1c740d381ad0e2e425aaa3c72f088a1392653c3e3194d551606c912aa6e700349b954b3a96623c267cc5b70d36163266ac04701320312660ccf919820c2466a55438bfe16321c8c5510a9a02442fc8390aa8315ec31647d180b60fac0424531886e32ba23fc53103a9100e2a8854d0a96192c23f87d10fae1f0c40084030ada4bcaa9fc42d19f554f62a8854b085e191423f553b99ba54e61f08cf4aa6f03f42ac44f5807e438c223809909ea070407e80c4aa6b02640135533812e009aa98c42f19ed54be0498099210d54b62a8854d0bea100a1c7c74d071d546e2a8854b2a3554ae3a2838283eb167c0fa50c9805e032c062826b01ce4322a94c52f2501549e0eb93d6a9b31a64399534f839601ac9a7532381424c8a032c06529b154960da845283bf003c0ef5057a0ae0842a6cc5c50799287650e94d8aa471a7c27155218cbe0b8a617cc2f0ce219b461640df81be083aa8ed0892a3a105232ec6610cba1ccaa8fcc530cda3142a8ec0db0561163e140936b045a163aa8dd3b30faa11faa8cc5bb041d545e0e281c7127d1f563ea87bcaa2b195c32a8732aa2704b40979162aa231a54349858ca96f1894a5b53f98d464fe2a87c3bd103e06fc229550d8e9245caa84c5d92a1138360f98e0caa1719ec9c255098bbe1b5aa83c673270953e634b84e2a9db011c2d283b29e03352c7c883e51ee90896a768f01046208947384b09a9f22c22a82c5c10e65540e9ce85e6a9f753ec2f755018b760912a7ec74b20f52c9e59394fca9ff4a5c013916300b20acaa7ecb250ce22cea784c21504523c2224fc4d1093e132a98dd31b0de94c262d393090c5553ee12285bb0bcd3c369c785b90bcd22867868f74913f227c450802680bf15f402f54ed9ec253b474b54f9964a172459153f98296487485293f527f153de39087290d85385e2dc83ed0bd515062d0857b0bfa441c2f4417f8a824f2c2a3417b82f605fc70b54f58b5218a2a73c39729cd53ce64a8c9d0a2e2b12a65c59f2995060e34d8182a81b0ceca0654138d36504a97dc59925f553c63a390b289231b7c24851858db646129fac5c527e9198e0a28662a6731cd499c54eb807e53aa780cf01042e3a8aa77cc37186a143454f54ed84363bd2a75c53d019553a67b18f57087a36eaa73c5bd0b195396929842f086e10746ed54df8c820e64a6f94529bd7406c6f584252069538e216841b1ee553865b58b7108ca2dcaa6fc01f2249534e5868b0b08e22c12830d4d320c2534422f8c46a9bb016c82d54dba00e3c2c10d8ec8a9b33a7c7c8821b1df9535e2d0862ca9ab3a7c7ca830d1c39534e83094d118bd4e7e020939ea9a34184235845718e5533e2d492b2a98716f422293c2a7ef0164106537b8e561cbc2729075837213fa7a2c5150a4231fa56ccad915bd366e20c8d9a9b4b371c10d8da49a3f4fdc588cb1108e24dea13ec27d1e8916fe2df820a9a3b347ca61427da0ea3a3c13e8d9c95b3347456c4b11962611945884f459e8a37bc13b8eeaa99b10dc20e8de4a58b358c1f38fe6a02728fc52145cd8b9e17346424e81a026307a71dc0912589310e6278c4d08ca310a69fc1e50531347e7408d3f1a3d38e671c8e41095238ea6bdc419085e35eaa65c5970b263bc27f1c5950b32167c8134f1d88323c72106c5bf041912cea6584b309563f8aa65cfd9095a3f42786cf9509663872766cd4f046234820fbc00f03ed35ae7668d6b1a4e086c69b4ecd9e1a3b341138e769e1b08641198f0c880f1f2420354c99a963bf4a63c2191d3d53167bf8f7507b2352aa61cd4b1f22089c77e54c18b6a52fe2d085eaa97b456c8f381050ab2017aa5dcb05161a116c58354b99a963a7c1198f90a96b358c75d82191e0d451e8a38c1ca96752cc2358477120552ce47f846d124952962308b10984f1164613507584f241d2a4fcd4b07c63dd2a47ce07029e3aea066c445019936b60f38daca91b00e468c53819f263dfc7c88f830c8a4e029ccc27527313cc66c880ee84f710742178f7284eb09ec79882751d494e667958f6f04f23a62625c50d18954cce7ff90072012375c97b8ec8a3d30cec8f4523b8022007c06551cfa47630f28a3d059186d239e22188e6a0f3370c7ba8f831d3e109480bc59f1009404e2328c168d533d747c886a91f293fbe1cb839507e53b1e12b80b70535379e1cd8013072a009409884ca99ff03ac2a2449382de124a4dac5a726f91cc62de8fee88171cc43028269291a026c0e041a9a73206a41aa411b9bce046c205843f0876405a4d4c53121452616054882c903b04f424641fb83ca0a5a029c05303f502be392907b015d193609f864d202502be3928e89015d203e29491468ecb1cd440e4483890642921e5c7ad239d062e091813d06760b540af848d281a1c6c99987a4831341e41ab40af8ace02ba076c5390e1902be0c58725031252d41988387038606c4a5983cb01da528c3b2873b0582192c0578b9c8ecb2b14a47949f1d8d03b61e58189296652d419880ec87970624a5a83310e4a0e1c0e194b30362062c1e594a3135204f44ab8123294a05543b287a3281a0b4c16a913b13690f2e0c494b5066252cc0c583ca831306240c587250b8e0e0c1c383310486070ca59898501ea03dc6808d0706120bbc1838d0d1a0641bc67f40ed81da03dc239847d101e2932a4fc0a918bd) (ReplayFast.packedGroup 6 0x551ca8a46ab8d02159c66085490a96122c27f81b92a8e545422983bd0d56169c2d18405194754ec60e46ab8d02114c1de82b5081a0e642b3854b29661632340c567011633042a6854f0a96322448e891b18f61aac3408c8f0cee1b6c33f8b45240a10342c68ca32a96114a651c54b0a9e159c48e891b011631ec6608681191e19fc33b854d19121aac36d8b45240a10342c685490376111c27f939d2a9a12ec1f846818ace153c2a58c8b0dd21aac0458c7b0a9a32246608c5508ea278406c8ca3240612ec3404ca38ace022c2a5854f18f61aac6538c8b18aa328c374891b123a15346448cc10a9210342229491080a16aca8a858c994f152c2a78c8b18aa11d44f080d90c261ba42a68c8919822aec229840d0e5652442028cfb097614ac9c98abe9947152c2a7863d18aa11b423a8c3113c20efcaa84c8d8dc6163420685008d57159c2a7854b011631ec2a68c8918aa14cc6478cc10982141448d891d0cd21c6c38b8c8b0c2611b423a86f31862278441380d9102e1a04206952716521aac64686750cfa54445a292b50f951aae38e87170b9651bc3554c95824a207a61ac4370862338a4deccbf19ed23fe32b8659272523c63098cf6903f330465e8437085e32a495b8cb68fb305d437383608117153c2b3854b01164444aaa8c8a8fa70dd4328444b8b724ae2045c08b036a06fc06c844b0fa642342a6854b13ca325c3ec955b18651f6634b881e8fa7112c04581bf094233042a6854b0d4e1f4c3ec8c33077a23c48db881e91db0fc494d83f68fb3112c04587d30a9a152caae47d3811606d4846452f8fa6329c670444b811606d4846808b0a923304225951501b2152c27284f7089a0e643ec95530a5e55b23ecc08b089613943ec84f7089a13bc206869f0d2e152466095150a9623b447f88f18b56168c1f848ed8942330447185790d0d238e1cc8cc10d3655b2407ccc119e610b421a8cdd195e16ac8be47d98896022c272910309ef1ca426b92ca89cb03640df85490e6613941cb83c7088e0ef42a595530dc64a3c6fa8c1c89cb139427b844c8897022c0df872f0896138a3e9c3e107ce328a34dc39f0b561016202869a8f9b25b423a8b308f971524202873309e61a6e66f842f19f51a068438cdb251e470c8c346518a5247f44074405885a10cc67143c9885e546a1c9c5ab076600442c643918b461a0215ac63d078e114a085cce707c20f6c66c408b998215442a6854f0a960ad4471872f0c820f24328865b0cb2440c27083bd088a06e40d9908d186632542368ce919e2334c08583930fb21f341c88405199a022ca3d43c98e5e513c31c84a1198231041de83c9088a1a6c2d583b30022539a34dccc10a9a1a6c5a285a70b464a3c67b953b0f961f4c61a48e3856a114c1de854d11c642cc4de48e38a9a152caaf469b8a9a152c00888ed123e55a48598082880716ac1d6439f8732169caa142b5894233042a4854b0806421c2298399081a0ef41e3852f075a1a6c4718cf72a2a16348a681e3056a0e7c6658cc911e2230c1508cce91e3157c27789e725b50e7e2a5839f0ace23c2471c40308a60ef4297869b085e330a34dc453078e0ef484383990a921a6c2a588e291ff0e6432c84ef0b1a157c47f4cc388a60ef425095608a5f33042d58cdd1982169c67b85a3085e54e460f864519e9100e660854b198e14bc2d585a70b46100c27784450abe55ac1f88c37183a32fca9f8ce2997f10bc3e9c64519c114be6608cc70cb21cbca2786390c7a14bc2c64403998216ac2d1928f080633743e5d5390f9654b46768cbf0c8a546a3e5c7c30f721f2c3e9953d2766330a201d28f1982168c2d385ab19de338c67e8cc507c2100c668528f9982169c2d58cdb230f33bc20c8ce2998f1cbc94791028a5f18e431e872f094200440f1944b2af60ed4663855f2166461c846852f293a06cc8e184e3088a5392663c1e30c8218f4660854b124a230c46694b308ea0ef41f8884d07e621a403f90e711260ce40f98cc6aaf7152cabd81b3211a23faabdc72f0a96207c471c8ff1206238c859847b108d1a6e3718733210e1a6c206858c99b710742178cdaaa1f1c94391950eaaf315f42c083c72ad955de02483b4aaeb05bc0134ca58a9e152c2a88c6f229e17749398a53163a27540358ca4aae72c742f28c74a6e300349b8557186764b7aa09c48b2826494426f87290d3e06e4319858d081e140a672d56b256633941ee8ca4aadf26fc61b8475183955b65a2844d08a610340df95230b1955ae66e83d519c955a666e83e319494e1e0dc81bf270e140a947c72b088a4a3c27055678e92179aa98d53119b955960eb81c0a59706ec2238502a207137c26e81bf0e5e114a31ac63519e93a460e8910298370cec74849e7a4fa1a5c96549bd93ce30d44de8c1a93cf55944f3846d13955596237847b18b526f623a89bcaac74acc0835561875a3372aafd5491865557606c89e52ab711bc62c5559889a113c3979557837e1392aaac9e108ea31528fdc44d089e1cac8fd520389f613f43959202a34305d48d0555391e2213423788fe99d7336c2168cea8837106420d8cde9e8f3d1c22646e38dbe1b8c2c652df8e3a069c0d6871725bd339e67383d519c1554606c8452aa9f01241d9554d8a9e152c62a8c3108da322aaa5c5492a09552662c846d1929027e04f8416a12f)))) (q (q (q (ReplayFast.packedGroup 6 0x40490b80ea856b042c2a8854b01160ad46728c24856b022c0cc810b19820ad42a8854b0a9a31c42a78c6f1216243427b8c6b243a2fb455886690e3a069c0d6871714a613942068b3f18e913de1d5941289cb152c2a8854f18de48745f68a53081a2ac42a68c710d2e53e4928814518d604942728cb50d7e23b2272c04902651036198833b081a31d4271c69708931d2436542b58216022c2a8854d0a9631c4486890b03322ac41f882b50dc60fcc034854f18de48745f685c71982294c20684490d2e425c63a44498aa2152c52985c71562153c637854d18e215242719251036606fc635812525be31d435f909d273e32d2206c33b067255ca15ac5510a96153c637921d17da171c2a68c710d3e17649288a5318ea31ac0929570833306642be840c8333112415a85510a96022c2a68c710332311429b810b121a242c66086e30b1a196498e90eb0792524467b44498a96022c2a8854d18e2066429b85350216330420dc5830d1110362a8854b011633042a68c71033214dc08585350d11101604595692a76368cab543c9886e10bc65642b58216022c2a8854d0a9631c40cc8535076a010c0068cc108064adc622890d12160ad437183c9264e4a8c98e43c98a6233da15ac5510a96153c63783c3194a23b20ccc2b5021615442a5808b121a242c2a78c6f0a9a31c40cc909b008e0ed49ca941307861b8a0ccccc1056a1f3c2a8854b01161534638816b03310ad6660808b0aa215342a58c7111fe05ac085890d1216153c63783c9188a101415a819d20ce07448a789ba8333074c0cc43c99982022c2a8854d0a9631c447f816b021615442a5808b121a242c2a68c7119823114202841b056a15ec8758cea856b1b8c1cf850082170ad408583d31982168c2d385ab0ae6022c2a8854b21d60f246228cc10b4e16ac61a43c9996632c46558cad0c8a0f2215ac08b0aa2152c9478c44821733042d185ab0ae2022c2a8854b184a042c9e1852e81170ad42248cc10b46169c2d5808b0c6a543c272854b186e26f460e42b581161c8c31a944f2a1e139427b82b50e4a152cabc94b30b1a103484380d91bea55ba31ac6350a9e13942a5891b123a13dc15a808b0e4a3154645847508da278461880d9231d18d6272854f0a9633042d385ab2a62315227cc1d7070113de045854d0a9e152c2728c8909ee543c61944f789ca15342a5954889cb1d2c04543c783b2158215ac08b0e960ad21c9c34127c50ad62a583930a9a022c3918725198219642a78c89056a0ef4619858318b211bc4f280d9210e438c391875f09c10e4e660865901161c9439084f7072613fc9c981b103720f1c40784e501161c846608659072613fc0dc87230a9e152c2708c5489cb022c3908cc10cb20e4c27f81b10ac10f1e2b08cc10cee153c2a58183191e315455f852b06ea335a1c9c08b1982160c2a583930a5a13142608535078e2aa4525812319710f1e66087052a6252446604393811633043828393078e139227bc44d2596421a272c54f0a96322c64785750b06315431488f0878f022c66087050e8e1a121c9c08b198219643928723056a0ef43a58cc108061c142c585890b0615f439287210a92152c3428811213a54ec61b8c3b11e2307215ad55708a5022e660808b0ace1a0415a83930cb219541e39559077a13949c384e089cb33042ba854d0a92152c63f8c33098219d4a8a953b0b8e18d21e3ccc10726196434085492a2a111488143938d02159c660854b078e16ac2d1844907264a3c8eb8c1c872733041e385a708920e4c15a86810ace022c2a584ef22060ef46148c1d098a14d440f84b9953a048c52043c78d020e4c25c8567011615242a583c7122a122c88183bd296512e61cd8399072e3d1a1e3cb452af255b4371858d081a421c27b873287270ad43408567011633042a685490a96248463f891f0972130488183bd078e30cca9d8449168a16341c987290d2e540a1c9c4e1037e421c3038732856b1a042b3854d0a960ad41c983bd2abd112666085ab08910e4e3408cc10726196488143938a9a159c2a582b51242247c340808b18fe13945a28453037e0e4c66091032a4612ec1cf840518b11396660854d0a9616ac2d1810b07e230ca1c9c5670a96153415a891f12421a0466084f907265564226865916890e4e2b382b509f213942a6808b0a9631fc3408cc10cd21c742a481a7035a1c5c1de8c33072619d432a8c9714c60d0468583e70c6a1cca1c9c567056a13e42a5854d123e24845a2839289f315342a5928f18b10e4e2a582b50ace153434083bd072513962b3854b0a9a0ad4340872b0e5a0e4e843955d18650ad63408567011633042a582b5240647ec1cd86590916135c1de83c7122a30a41c984e5210d0e4e660863929ce0e4c224c5a32a750ad63408567011633042a4854b056a06ec22484472a2a1394394869f09fe122c48a88e318990ad620686810ace33042a582b509f21ca4395865708a60ef4a5983991982152c2c6839f0b56168c3e58ca289f31a0415a83990ace022c66085490a96329c35583bd08a64dec24584f9122a313434d8c8c8d5715246608681194e0ad420683990ace022c2a58caf195216342d586ab080a3132654c5670116152c0088579195132be2a48cc10d02329c15a85670116152c2d3839f002232a648a83b10d55329e32c84ff0372) (ReplayFast.packedGroup 6 0x3d4c17a8e2494770ef4aa8425984b2449a33ec67d22c9280600680809293105c438932489e7181c279841690e34c8c8478412905b15f42ba85e690530bdc184830d1c511ff63fe82f5060e3eba3fece4b05de38d23bcc1fd05651dbe09e877928190f2e295882d030e183c3b783cb0531061e0af836f030d106e2b9841a84f309e42cc8215054219243fe4797898e02220cbc19b256e065a37cc5a10c510a4e14986cf94da25242b3847d14d10a4e8e482928c334d9ca8a45558aae46fa149ca710ace295c438886f1912252406b81d705660ac414986cf0da61b4451d8a652362097c2aa817503821864081930d0209186603081d701ae0e041b08321022a0d340a6823d23a24342149ca7114d2280451186f910521e5c30c837314ae035c158824d03ae29a408180a3149e0a4c0f48a11021611ac5224a0194ae035c158824d03ae466451d836b2256280461ac52306ae057c3d981030eea028c9c146f994e21ce41b98619186a1be230cc619149d32262b38a6908fa29b263bc5750c5131d62d3862c94af295c2b38a6894af29b4320846514ad31c623e894898a7057c1a94c358a3e293a619c4d12746133a618c4c1184b16ac1da4c0da4720d84370868894a730345338a4b08b6294a606d34726892fb63a491f8972f1b7488b4b7b85f23a9a59fd2e5105d2afe1de8aba95631d248884a6394b6159c52c8471149127863a48386937b19b47b849858e9241ea48fc6a72681246e1b581a8922b0d1c34c86ca89e313c424c490b896638e247fc33d06822c5a433d51f0ce24252432c86710ca009a478c4350866378a471c41f08623b4a40fc5ff082d17862ed85e10b19203e4078dcd08323742407c431083e3f3a3e9d44f09c2070408992868f97168438b86288e8f3f4c7ef84ab1c791cb621b842f1bb91c76a668def083e40da38dcb971726186465047178af615cc2f444078886101a37bc5810af217a2355c5870af218a234dc5850aee18a2340c57b0ae6179a33ed0a520f905e60b38196806700cc0bc80b08ca3166485f92fa8c6b16c42e8417d808204da0bdc17b1b1605f46de45499546314c2918c4c8a6f11c45bd4531a3e60942203c419080e4eca256c6cd1fd63f7c25484ad1fa6460471e452f8b524ad227bc047018905be0b7811e881f087ca6341f9881e15ac2b481f903c1103e0f7840f0f0215b43c881e089cb165411990bb23764c52207d30703dd1036507812314fd06a619b82d50d1e1b4c0d4881327b906a63d187ad0351100e9fa80e300c901b60368152856b06cc1c441ad8d2e13720d5c127039a05520d3c67d0cea16320ccc63f0e6505460e880bf033904ce6818d0d05ee3402085c1d72485022e2b3808b198215442a7854b18de042c0cc8ab1056a100c1e1813302a2294c2a8854b18d62ac409281ad0d7e179458e8089067a32d20a8c5c70aa215342a58c710a9e31bc33481ab034e1c5c24590a517da294c0a886770cea060c63b8c750372048c1ba925921c2206c282920682a3152c2a8890b121a16342a78c6f0a9a31c424590a517da171c37186690e361c5c0a88c7524b2204c40a87a30fee5034169840d02ea0b54606440d921a242c371850309fe4534282853306ca31dc606836f0ded054624585490d2e03ac0dc909d0c06140a099c10b011615442a6854b18e22434485854f18de0ad420183c30dc606645588cc102661a5c206848b0cea03ac0dc8a530246140c27f839f098a0542206c54f0a9615440458c6f02661a5c0cc8ab1198219a438d81ab034e1c5c635840d2a0e31dc3e98a52881b15442a5808b18d6100c2a78c6f02661a5c15a83c303322ac4085890d121615346388cc10cd21c6c2a481ab034e1c5c2c68a53024a022465d840d18ee44342fd8c730c8a32f2206c65106ee0dbc5bd8c0d04ba4cf20a8c81f188904ce2a7854b0aa2022c637810b1982054409981b9081e1a1a0d6c5510a9631ac63a854f18de19a438e81a7035a1c5c59f8331081a2fb42f890ac881f196432a84e08267042c04585510a9a152c638890d1216153c63782b508060f0c371840f0a0604cc00681511982476420a440f9982054408593d287930fe401f94e4826715442a5808b02a231ac085854d18e22434485854f18de0ad420183c30dc60f140cc8ab119820f2432c84950b1a009c622840f0a02294c09992db19290f26660808b0aa215342a58c710a9e31bc485890d02160ad420183c30dc605441da819909fe151c38485510a96022c62289bd18e50546085808b0aa215342a58c71121a242c2a78c6f056a100c1e186e3078a330424583c902a2294a1e4c4c1075613fc0b9c1732ae905462a7854b0aa2022c63784030a9a31c424582b5078a0664558890d1216069c38b83f902a205cc0ba816f181a009c020807b007e132c4ea85050a66311463b83c9130905462a7854b0aa2022c63784030a9a31c40a881830916042c486890b056a0f0c3718cc109fe14cc34141518a961544045854f18de100c2a68c71091642945f6840d0216243448582b507861b8c1e2819915623304334871b034e06b438b81b9028a13fc2818505098214cc1fc8c4518ee01a420283c90de6209c3b48150880b00fca9a44038a9615440458c25080a13942018cc089cb152c0458551184a042c2a78c6f0a9a31c4660848b098239bc959909b24e6)) (q (ReplayFast.packedGroup 6 0x159c52a846729450c660a0807f19ce0e3466e81e1003a003c1988a1b00b6159c1a5831922f6074c35689e31922322c5fa93bf19251ab61cb83bd01ca43d218cc38d00fe33740f083190d591eae7568cd91f611ab61c68567028201fc66e81e1003a0de43569071077a1ac64c4942316f91ab64f18bc905722e22348ce071cca51ac7284319a5fe0a720a0c38d069605020acc691027e42f48ce414180fe339c1c68cdd06620fb41f585f7076e01a40ac8a6d128e28cc34685670282528c8ce873d0fce1f843d5881306321ab4358847305ee00120acc13f19d232245fd869102b133a60e681cb0ace27aa673c38d068a0e3466e81e119ca333c19883b700d2283c5958ce3068e322459b4ce5942a04748524ce3839a32aa66ec23d27e9336e84482ae994f3b5477284ab1c0d323624789ac9437078c01181e0935b051452b47898d2e51d22fbcfe329963b642c88ed6889319cc33c858c871b200c1c643a5807a32321c6c3a507da0fac1c6821307a6337476a82fb1ff10e961f683eb0ace336c1c68213089209ac7de952b266e0f4ca658cdd0f120e9425085f719b248dc3428ce28bef0f4c1f694cb074a12843c8807d07d6016c1cb8eeb1b3a443c01d8e07195a009c97485f6874b0e841d2842f007a3baa3c4d4cb0f821e2450d94cb1dd23bac2178ca688930e3466d83ed07d644a47de8449135a27c2224c213089132368d583a488930f4c672844919b926b61c68cdb07da0fac67289ad21223232672c24704260f4c66e940103fa4c4415c83411455338e8ca904899bb3f4c7f48ebb29963362646c4d307da0e341238cdb2586500414f8c8d272e0de21c6ccdb00b60e341f6907d19ba337e3a4891499bb4fd414f8cdb07da0a2401f8cc9191a323ca024cdb8ace0e5c03d807f03ae45cc39187250e4e1d143a48cdb03c64fd483e80d7222a44649cb8dd90595336e03d83ed072e333c0f0801d004646947de8cd780fe01a42b78b3716622ce457d81cd0d1e04f419d866d1b11332e0ec810299930fb47de4ba19236304a401c7490705200619a8ba08fab484484444819bae3fe480384810b261f543c844d5822e0b2c081415989aa05623fdcaeb058225aa3ddcaf1058225c2329c72106c5174609193e0871b078400780808513016c04042798e8a4c5a002c1e1199e0fac1448ed507a609e41d1803b0bee3bac01d8005071915be03f8a0e871b0e3400e8e7d1c0e16c49e08113021e04442e8829f05423b9475687fb1d1e194c2b785f30bea09a476e84f306c117de7038ee70226450a144cccf07d60f4c13c83a11da909e61e987bb0e9e17442d88e7c83c30fb47de827903c2164c66783d305123bac791803d0b6217442fb88031bde1e241658f3b03dd0a262c98ccf07a6336421782891cfa36749e082a105963a3a144c42f0c8e164c1448ca70f211ffe2e0869707a11f5e20c90368f2310c401b83a28bef4bcc8dd936a83c307841f5901e83c30fac0f0828904e60a1c79b83eb1bba0b2e0f2805b072e00fca9941e1859609e43238591199e0fac1e98ccb0b62174440087ff0fae20240f081e519924b2476941e1999e09e43238ccb0b220f4c2d885d10ff61e4484081e107d63cfa0f0c2a10bee396c00381e099930fac1e9805b072e10147598d99260a03d4746848108824222165c2790c8e164466783eb07a60a0c16581ef0f061d3c2e885b11e250b2e01c839700b60f4c1f58ccf04f20b2c01f82830c8e33247088cd7080a009c788841d026202e45b94cc98506191c1f583d30b624bcc3fd87ff2102202484292c90542332466bc1e5053222ba664c03f00b60e5c2028027012e3cf2165c2830b220b2c9b581ef1b4e00a42d892f30ff61ffc8408809210a4b241508ddb199236d2165c6470b221e143c188090e9e17442b685b1255e10dc6d34279999e0fac1f683d319ae3f8c13c8ded24b620148138de101ea192416592fa84f30fac1f68cd7199e0f4c02d8397007e337401381e519be0abc1568f210e4a06d48468cdb1e2a409c7a0864904f22144239892499b7162c2bc81e529be336a66fcfe319be33868248cd9885e336266fc1e51e2a409c7a086490542231266ec0970132336c78a90271e82333413c4cdb9fc6336c7a4903d04da520a66dcccd19b30a0c4024cd399a62c5266bc3ed1dd1334e57482c112c933460eb8102999b10bc6664449928e0cd41a089ab13e21a642244ccf87da2872664c1e50142009a110ccc9044208b47414cc99de208547924cc799920d3450a8cc6999b107480a4ccb87d63c4a664ca57198f51c41e84493892615124c1c2b30166260a056c08f015933166628e7904423b5a662c22d042a3c52661ccc3045a085478d4cc39dbe088473d42598b060962660c2211b3d32fe0da82b2997b10c407a8964997710bc7f44cb981b232de0698414892f3c1c1508f3487870e5c1e1814509c2125c2c64cb58b2616c48f84cb3996239d41108ebc996308b47844caf88324002651c419194532b605c93729957159c5984ca9a2b20a72653c7bb0f7a32963a78809278a1742651c4311bc932869cb94fe992f1c24a484c958c963ba2647c23704523ba2646cdd31fce163c75d4c89827e42f49464a6581ae0aca52bc69709c1203636685e91fcd193e406864e85230a4413f93bc85230a44752828b1b9128563518a14948b) (ReplayFast.packedGroup 6 0x333c3dd800100b601a41db87452a5618941988cd301020e1c0068011007e070c0d881b725ce135439884750f3d135636e8397237a1ccc2e094b68307050400081830e8a1354269869089ab1d14908805b2a56189c3128387036a0acc39785bd290a512c1a641838282000426a818319ca429450a866505ce46c43174183828248442b38ccf28860d340c14691997e0e1a0c1c05b07da000426a80810082003c8d882e11c621a1491981830aaf06cc1c044d582824844000805b07a212362b892e28903167c1d24143872e16042e0832d292e46920a0c3ed27ea050c02d8141010200fc8a98001053e1714885907d03c60fac1e9917b0e8a1b3c3f38e3109aa155c24686a30d2245942208d7909011f9e3a286fd2a560c8c39982a9052e134a367c745063a0e0a2abc40d0aad1a4683e83ed02861d148bd93f500b60504040803f22a600042e2910b03c60fac16484d5091a1a8c8b286410e660c8c64786908d470e5c85286a309b2060c39994b709a5050e000862f0282454c00093f520fa183c1f686cf0cfa459426c81430306159c8d88819215a0d1c3f392331c611f9e3f38947139e27cc4f589b7100a27c23f3c7e710e3317c405c467188d20161b593a48fcf11742398c728f6b399c70382f71c5d050e36791650cfa05048a9907d27ea46c440c90ad068e1a140a187b51af2321c80547b58282454c1f68e308d9f016c0a08081007e003c8a980010d9e4fd41f583ed077a19040718451232e17fc31494910aea30cc17391370f6a159c71887df9902276c2398c4e8f6b1ed48af8df1209632f23ebcc950f570c0c17d900a8f3f24d4644896a8d9f016c0a08a008d5b44942c686010561050e02d8081007e0fb42b3800100d2454c36786ad09aa050c4ad897113da277464787de82870b240a18a81024a2c92356d3f5053e1ab40e98381033e43ec9528e308d5b321409385568d2303d46e944d58282454c9fa829f07da13542ab858fa35a04a44ff45579b1a398c2c78e0689ab05048a989db14c62ae4091814381ea36320a0c07f27ea05040a191148903375c7fc8431090107863908666828701fc83e93f503c6016c1cb919f028607820a0c39700b6078c2e2910b00f601fc83e93f501ae12540a081d722e6445439290ff2232114426a867c892b059c0e881c1020602d483f448d8dfa1c0426843c98e821b2a0a0c00100fe4fd406b805b0b8a442c9e78141003a134c88c935f02da55921c6d50b0c5d0b362fd8601223106261168ee6828301fc9fa807b00b6078c1cb802709a60b32077c7390a460622059cec90502375a000c05b072e286c0a086ad000201ec05980271d8e03bc166d3972229078602d85c52216007406b807f01fa482408b894902df114433e40b3803a0784000807f02820e3405985c521f64f3c166816f0cfa21c422842cd8166171402d910b0282000406b81d7022d02ce0f08cc90282000406b807f0d5a0fb41f585f707a6333c0599191081a1a420f0c1410002035c03f838d00b607840898111021a043c16682b30b7a331a166c07f0cfa54dc88a41e18282000406b807f00f60e3450d805b072e078409885c5279e059c0e8910b038100061f68fbd0001075623a845b13a900160ca81d480030f4c1f683eb071a050435680010242016c0208081047a0784088921104260a7c19885f70ace0d141a589d90d6246c400289ab13d6275c4db82d508b21eac2ab4005859a1e7c4058567011600145fb8c1314ce04f448d848d193a45ec562400588ce11cc6078bef1236187c2ab40018d5a0e34198805b076e01a40008213199e17149bc80050792159c1a38081007e273c14e8b8d248a28842338c8916fa0ef45c443c981f2273a002c6ad0792001467480f9128d0f264c4856708e62e32002c05b0002084c1f583ed000a0f240404005999e084c50d805b072e00148b2867d21120a6c202849521f1001666785c5071a4de41db8069077a159c002847313c60cc41a38947191248da002c33119160d1c5338c89193500061c68001047a2c544b784730ace1f32000c6ad02820fb41f585f707a6078400e80011dd200144d685f31db2106477045f3885e10747694001a4220a7c3eb88050002394c813803903de1e143ce8809059e187407a85f30bea5162000c8050fce28cc0f78001007238442d8878b1cb528ce3c28ca50f051f5e00e89ad14661f5c66c841d1c9e0c1c7fb47d78fae1f9e78b87e71ca928ce6708ccd204d26b6908945319b51f9e2d88039258d1f862b992d68f13016c8ba46ad8d5a09ac0a0838d1436016c1cb878900f6035c05985c5279e1f84320920d210e423c050802702da54dc83847e184d605043c480d7016617141c686ad279e01ec50d805b072e1f8401387e7059644523f3d1191b2203f4a1d47e18d5a09ac0a0878901ae02cc33e805b0b8a442c08b80fd20e102ce0a08a1b00b6078490882b30e5e521431d80b307851e26356805b22ea41c2356c26b071a01fc11e81e103be41c22abd049203e4f04791414187da3ef40a041598576159c5764141871a33746678141141e338c6738afb06620edc034855702b22caa2abc38d19ba333c1f6814119ce016c0f083eb0bee05142ab8a0f001e02041e981d706322cdc4d687890226045c59180fb024e41c434843198d4e0d320a0c07f02820c645308947077a))) (q (q (ReplayFast.packedGroup 6 0x131447449d7803615fc48ec849042124367f78d4b072a0e5ca62840f121a24467a782ef1ed124362c48025068a0b9247bcf950bdb0c247b4440f803615dc2bf888f1d3e103c119822f1dfa3e447ae85ed26321afc477cf4f05ee3e52470d1cb042a2de246ec59f03dd10966f884252071233e198952a90fb44a406248638cda3e52029c5b300a508968af90211cce12ac82041b7836e0892424c849119e23bc0718025002623dc098856710fa075c1c38725223209342c485770e921a0c2b391b111ba218c4968929282a21aa46ec37506d22382431d1b1121a238446e949b10c524360eb80d701c630d44eb891091ef517488a48efa3922122467c84911de02fc46748ef91de42440e880d7003600842c2857f24ee49d488c826712b64c641c048ef8b12009401085850afe0b94477895b04ce49d488c48ef81ae4444a3491290e4a4de415948d590521ff2467d17b0d360a723bdc1d324d10dee09e837b0ef648b2441c399073623548d088ee90a70e5c1cd813d027e233c92a891c9093159c42480e3110521264248567109d2126071884908ca214a40cc7491031220e441890d11ed275e22c89069357142c47e40ef86de03ba493c73b0b964d3a487c39907364cb2486c47308ba2432482c5770b0a18b2441c927121e1164482476f85aa1dba43ec87d10f6116444149178e8a431c89d48f788d223da43fc87f0a52148c48b487f90fe146c44140e38c820e5c1cc80e308a926460dc81b30335260e81f901b0952411a48ac16b2429242648a81bb0ace245c1cb8399089e242422c88f892b741b483d493586123ab248ac025002604dc0e9819a90330d1c1c14805868e1a6419581b321d11ffe33084988adf41f490840018ade000404347fb9bea534a2b7c00100b615bc3d3911485e30bc418487fc85e30bc470582f31bfd0bc6178830b1d691f9e908905b05651e7e67f85468f13075c874456f800215bc0434727857e264224ec65d0939173e3938b308adf000402d87a703ae1e7c2b791c90002016c3d383cd0ae215ec314829c8adf0b2c00085cf0ade016c3d3878920e211dc56f456f8ade050a2e7c00100b61e9c0eb85670b9e1e7c5858b1d08c22cc22e7c0010ace173c02d87a7057e1f5c8308c368faf075c3cf45cf8002016c3d3856f15624fd40eb856715da173c3cfc0d90205173e5d48bcf0b9e47241e6857d0ae22f445e786830cda3bcc10a8f268f132c345738ad48e63119458346cf9972539228cc5090a42146455a456f956200042f7448f96822b5c15f8b72836f32c4a038cb283074f6420a4143a7ea28720a0c141042a33020a0cdab045a363a000c1410306050c00083ed00b60e5c8e48741122a2b4404086270c4a00340078011007e544497383872a0e06c4172913a8283050c0c18741028200041f6805b072e48443ff93852a0e169c37e91c9070e02040da81b70022066435641838286050400083ed00b61d2448a848f01020034007803f0ade1b3c1c381b1036a060c394872f0d260acc172836125cd060e00083ed0282050c3a4848f0ade1b3c02d8081007e0a5c30081828e4f25b41608aec8d9f2b44972898321fa1a5c36181590b4e18aa206cb391662283c595840d22e115be0a1874926c9123e55881428307524436141598bf617f439941438282333c000805b00d20edc1cb81590306123c03d93b10ebe22545078b3719c615bc0eb81030ab24a1c3678ce516560f44644833102864b92367c141199e0564247856719ae15be0a08ccf091e056403d818300d2283c6718b37112a0edc1cb81d70e8a45cc0819403069a4a1c6448ce51655135609e833b2075123e0c181590282333c1f583d312de123c568856724225142247c96f04d6159c59893db01ea11cc80b8ddc8797259c9f741838f1205640a08ccf195605040ac8ccf166e05040ac8ccf0ade1cf42ad848f01f644ac00081410306491c0518159199e07348e48aef14fe2c5459c851f07963c7c581933d0a89123e00082cba39218ba0c1c2cb129905660a08001030605644a680d7222a0b2e159829509a505660c181d700f6159c0a08ccf0002016c03483b7072e13e48e4838706621c8c390815909aa2ccc56e8b35141a224c165919f016e02fc99d81c5091e32243198b28891f07146448b2909c233942478af9225a2c8226ac141199e1354351c471162d13560a08ccf09aa11c450542cb872e0b2c14b44d582b2060c0eb83870e4e1c8c27c8331239201ec0a08ccf0002016c03483b7072e0734644943d0d9e4ec43af810301a61a8c92084d48d47075c1c38723239213e41cb81fb250e0d34351832f02224f2a367c1d701f618bc05b80bf0d56009c08b86a324c62bda351cce514f651cc59644d582060a5c069888915b62b4c6728026859707943009247247e4ec4081809b250e4b9c1b082db069905660c184f90662050466783ed00d20edc13582bb02b20b1457881cd19123254a1e8aeb04fe09b41408ae519ca3ce41658dd68307060c0a08ccf0f76159c26a8381066205046678069076e17049f986a28b832814160893489ab13540c18ad10282333c3dd800107da016c03483b7038606c40d98081001a00fc97386cf0e461c841bf8361065a26d486984e10fae1702367c567076e0e0c19886a38b820ef458845c18ff632243cf82c1140913560c18ad10282) (ReplayFast.packedGroup 6 0xe1ca8003016239441ca8ed502130c1c7fc40b1804a0e541cc84c526ba4a9ca7288f8800700cc1e980530036004c0018082806f167c9a1400380660e541cb80031daa0f5476d400381ce00dc01983d300a6009400d839500260e641cd8085042602c4808901909ce042409c84cb026205dc48a88a9017e04ac6ee882b000615ac3ad87c325f104e61cc839b1226243c90a891509f624640d887210aca21fa084c39b072a406401280130942129c09b8e508163014c00983d30036021410983970736167c01e81ef0f0e1efc21683a709460f54814403780660e541cb901b07aa40aa019c395073200cc01b80b1021204e40a9901b083240d20a9c9150b1215dc2c2857f02a602fc45485670a121f8a0a9c91502a61424239884a82a724540a9884f109614f4289885882a724540a99281125a144c4904153922a014c034839507320e6c29e89210a1e242426484cb0cd219ec0908929229221ac10988530396054c1a0876b10361abc2ca83a52022139c80c4139821202c40ca8037006616241ca839902720c1c1898e511cba167c2118e6526161c242508253074904e61a88036821300dc0ee8395073200dca7280330aee1614314839507325394095870906120e541cc8425204102c6012839500260e6c08480b1021200dc0198025002604e41a8831386120c1c7334109806e16241ca839902120c4c095930b29c90c4e2bb85890d12008400991c90189042601b8021072a004c1cd810909960c4c06291c907150e8665d8fd2871716242bb8ab10d050d461ca8399195e3fe2189c5770b0a0e541cc94e50e1218a20eec39507325222095cdeb11d240442148ddc821300940098130816304c42674037806600dc1ca8ff927661f043de88090ec61ee43a69017042600f41cd9003072e3ffc012801b004215fc00980b10212402c18184a9061a0bdc7e388f91f4e4c64264853f1e162194282853b120e43348b88900821316242bb81dd120e1a2434192851202042448a89ab20090426250866902ee0e6c80183992002141426285351c8e23f4084812b09d607347cf40b18b12009400d85770042004c43d80b1201607743448de7098a391c091886483bb0e6c801839920020e547fc86e90c4240243849005121e41a2058c02500260c340988e46806f00cc029803705de0c1c0589017042607748e4914883bb0c1c184802500260774098825384260c1c17d801b0aee15fc6bc91511c7a4df498c86bf1c26086c73141dd8b1200942bb801302721a2473340b1872a004c7d8936d1ca100de0198053004a006c1ca8013073207740589011202e084c18482ef060e40e47db80371cb90776029802500360e54009839b2032405c109830905de0c1c8208fb91cbe00de2a981372292131401b40b1806602c40ee8589004a0e2c1ca839707320e6c17d830905de0c1c1298e511af238f472c859f27660b9c17287b90f7e468492a831d0e9a23f447d8e13090e16cc9a884010ef9094e2828589004a006c0108013072e0e6c09b88650a7e131429d89071f822404172917124aa23ea058c91520d2014c00d83950026406c80b821305de0c1c7dd8e610aa6452401bc151114900ce20788a5081e00dc764839b1dca0e6476e83951daa00942c2801304a6367404780330eb61d843e187c1074615ac97c83131dcd00ce01980b126a6381a129c40f04a63a3c01b8ec907323b741ca8ed50b1215dc14a8e9f1dd6165c2fa83a30ff21ef437486ed10123bb430e868327920d3e35f8802806f0e5476a8025002600dc01d8d9d1c0e04c40c68195242a3b9c47588fc84a7103c1cc8edd0b1200941d0879504a60d3c1738ead06a23b221d0c3991dba17e4048839b1dca0e5476a80250b0a1efc3c9840909ce3b9c18983a3074200dc2508ca7254e3672189c59b0625103e1cc8edd072a106476a43139dda165c2c98eeb1dd21c2437c40e3805e166485f81ee80a70e5c1ca938f00a60e541cb900f073240447f7840f0626211447383970732038c06c88bb11e6115415f888f24f202ba189c39500a635bc07b840e80a7103c7f78053109222ec189877310890c4e44f83131fde014c42488bb081e00841ca8013072e0e648e488f511e61a6c15f86131dd640bc6bf92530b3e014405f90c8913f3fbc02988491176103c012801b0042004c44f82bb11e523ae1cc839b1dba139c77248e9884210ec6f248e5845635a23b9c2c111e50c4e7f788e500a70c4c1cb8395081e15dc2c28d2911d223ac470890d07b234ec02990810f0207d413582830c5a1dca486c395072e34a44eb891d1219275e1cb83951ada3fbc9c8491d872a0e5c6948d6d0d7e40c41848ffe91d70e541cb8d6d1fde15dc2bf88eb047e17aa475c395072e34a447583d9121b3f6c17d8ffe91d70e541cb8d291ac60bec6b44313803615fc188891d072e0e542c48311004a0b9469488eb1aae35b47f785770afe0c4c17b890d1b0123ae1cb83d90b120c4401282e51f660e546b68fef0aee15fc475831305ee40c4486c6bf0bcd23ae18889d686270e5c47583d91f663f6c1898f1891d7355c6b183131a7523a6018803d1a55103e2078e9e9107029c6e1440f9fde352c1ca8397298a103c1cd890d1eba09141808e1d13ae4954475888306063e52441c3991f060e6c7c58589004a0bac7a782e7069e220c27384851f1e)) (q (ReplayFast.packedGroup 6 0x57400482730c6e06a400c83fd06fa079c0f18a1500a6222445a885d113a229c39b86d30a9e0ad4459868d0e3e205c2e58343282d0ad60f381e30ba5014e13985790b0e00641fe862b00a509ce0d485790b0e00641fe862b0012079444a88af056e4e620dec1e703c607941af835d0e5250720d4c5790b0e00641fe862b03ae079c0f2816324f2159c1c3872106be0d540ae81a90af2161c00c83fd0c5624c402988b4835307940d4939900a60b64436892f124a240c14193a4835322cc48d889c80a700240f2805282bb00240f288d11136014e15d93988033014c00c816311a221042b3847d1199014e029858b03ce15e417488030d05014e00c834b0af2162c34181e700460794008805305e204c400d838506a9014e00c8053069615e42c5868302ba00240d482c103ce07940de801b137a079c90988da837b079c0118011026206f43368829110e21bc0918e028353079c01181e50022162442a81a90cda210c0de801b02610576428800901a2079c0f2886d125e072c48d88d902ea006c1ae8923110a05742a6851706ea0dea029c85700a624c20b1c1e703c60d1415a40538ace11f449540198ace13cc00c885708fa24c200cc5f50032159c279861d10a2014c491817511b2079c436806b067a0dac6a983ff05aa2342029c1cf001203442a581e70af2078c2c083290bd221b4035833d02c634d402981f311a1058e43685810af217a4004837d03ce008c00890e7068e1bec4688121026204f43a8827302c62362310c64f245518762b384f308fa11c4423460f83a6471a2fac56709e620e423e88948ba70d1c029459b8b1615e42c3858110bd164e43c80a71085006600c8011010116260f381e506d60dd4421801b106d13ce49584f303ce07941b5837511ae006c44044f3909a00640f180110b1213cc0408d3689e721342c48019002213cc0408d268b13224c035886889e7224c0048019002207cc10b8219119a02041ffc5790b020ca46af83470bd10d9e00c81e300223a6477b80810432351a111c2231cf90d961b2889d06e221e21b2c36706d221ca1aac35506d60dcc44e4355916a0d9c46f432983c63472004c00903c6079494b82ad0e4a475216cc1e511623b3a138c1e505b20c3c6cb82711d150c3e13682811b650b660f2924a85af403476582f71f5109ce0f381e50035002600488c9239220fc13981db118611cc45e42738012444c4644009865209cc45b836505b2002445c858b03ce15e437486d305ae21d40e988c50e6e0ffc37a882710421e843d682d5061e488c7d7835502422304344815d0a6a066a1ffc61311790ca613988b7066a218216bc861038a09cc45b800911720b5ca53432783ca0ff4a4e829684e70d9416c80091172162c0f3857903c6079450a88bf064e0cc41a38345118e222c346832911921a0c369873527ba20543fb86f507fe22640f48e9304e63a9a1ffc365064e0d1c463832911921cd416c800911721b4c19881e703c6285445f868d27ba20543fb86f50c1e34fa194c861064e0d14445836500320044194889907fa20fc040806b1ad10ca643081e703c6285445f8327068a222c198813f06ca002445c802303ca00440f4917b10ea04c40918dfb1bfa09c43b3432783ce078c15ac329064e1c8c15a42d985b20d9600488b906d20dac1b288c887fb07948e483858d560a6216cc0091172079c00c801105b2232433688c7156220fc1c28347069622dc430808111160b540358d52870b19a40f382e885b30b641b2d17b10e90b6643081770046004409181311c06079c41442d78a0a148c94088c28013079c0f2801b10ea00240918860837b079c3fe8ed08013079c0f2801b22ba0d740d881bb037a0d7c390838505ae23241b281e303721ca419788b710ea0dd40ba88c10a2e002216bc0112115002641a858b03ce15e400f81e3002239247258e291c06383c279868318620b6416b88bd1c8a0d2c72183fd07fe222c01e859f00110d9643a837503ce008c00888610262048c4148e0282eb05d41b2458583921d922bfcc611892119463c45778b7609048a04553800619ec3949509270914ee1b0835d0c124dda284c4c122cd0e8e85b83a289fb12c42558fe089d716c42ca821b0ba5139e23e847112f912a6a718f8508323dda243d06b1ee105ee0bd8e1e86cb079c0f286e706c907eea4e81fa88ab140c27e86db0a8d09960a78d4a804311d422d89408007000c1358905109209ac010858504ca054a215c34b2a5510a628e8b5c884b18a414c440f8e561c32204c6990659100639c917e874f1a3c1d343d78e521c321d3c33b168d0e9639d85c918350e6e8b7855c87331d148b943979b623ca474b82771b750e560e692948717035c3bc42a386660a8a1a8c7f70f49094e34c86c683bb167c9a5413982723a7a0a9cf3b273104e609c8db705023cb209cc26d04ee370a095c2f51c8d042679d8f5c810b0214114821d1cf9021674f82171df9014e34c832880670f5422187910f9210aa00dc16906b9004e7ff83d7200d000e01980030212004c02983970036090c854401b872e0092009c05300260f4c00d8084821300cc1e9801b0026014c04180b1866213e2012c3d507c240b2001c3951daa000c2508395004a04247284025804a004c09b4003872a3b5400182ef1ff1000e1ca8ed51f62000c81083091ff1) (ReplayFast.packedGroup 6 0x31a143c26b0c5d0a161438eea81670a1405942c78222009a140c281058d1d7602a94448e2b1c54093812912651c564a1812312a515ae18083051d4d13ee0b984fe8813187427d432d88120cb42db85e685030c3452240ad8e2a49747b1408f850202b42b5808e815b03d401a875d0159023e07a808f25de02b243fc32709bd02b601a80ac90f7069c41348799eba3aec10a8f068de30c34805465f8cbe0b9230fc6f10c3d21de4b18467160d140630e850090eb3a7c70e82f51e9d21ce17a83011f4105c60b8816d004d21be30381a690db50e4231847916391ab61f1822b0d59136e26d91e09083168495a47db90821f6a435cdbf083e3dca434d3750b52558a13dc27b1f0e10647bd486590ca21a44b18b0b2aa21cc2434c47708c225b4aa88b1c90cb2c34598896f08be554458f45d38ba6499a12fc25f02e246bc158485790ae08ac1168d8490c314b407587230ac90186030805d0381217e0dd90f71f4618e42294665823a19949894531806210c4298453788b614da42ec0411055216639e903321261352362c6990d89215e7538f9d04663542209c4150826181c27f4855855251b2429c1c102ce20aa428d48f1a551c4e9b38712909f4d9c8f54779a6ce1de22ebd3670bad193e9b3864e8daf4d9c36b484da6ce54821e5d367079505669b38158893b4d9c24e4495a6ce12523e9d3670fa506669b3819889eb4d9c27a484ba6ce4e32424d3672a05211e9b389668cbb4d9c32e4845a6ce415a2a0d3670a81210e9b394d890834d9c6b8483fa6ce4e7232fd3670cbd20ee9b3924e870b4d9c1c24117a6ce045a1bbd36706ed20e69b391bc90634d9c4184365a6ce0d9241bd367220d0d769b3835c906b4d9c84e482ba6ce422a414d36720a91cce9b3873283834d9c0e0423b866208ec9d48ecc824b04948f448278b0e1b1a412d367031a422a3d6cac30f59208685b9368902b01641209188902311f458e48098f061d3c97847f987e616e42f447f78aea17a23f6c57d0d0d1f8e147843d202d1f262be918a8f87002c905426184c20d8a3e0c04126d90f462dc83d08f7b010409847b98b7617aa298c0f10a61142e4ae89550a16255a3d6c7a1155e142c55347a18a1a148c62e45078a0e14746254507954e141c55147958b0615d431647938b5218b23c8cb350cda2cca3bfc00b26051df600688248ef300fc8f54773897a4d623b7c5a30d7e4df23b3c77524e11d9621f8f7a8ec70c3471347618e424e523adcf651d2e0bdc7a54759838a51923a8c1231b151c7e2d186888e27018c7da46fb8bbe176417846f5a6ce44fa376c0e1004d1b9e23493fc8dc708b42ca802f00a203dc3ac92f48daf17fc2d485b907d20ec4005800d079a0f3c20b84450ba6187439985e70e8214ba356c283085e405a34dc045021e063409846938db61c2a345c6d10a161dfc3f684008cc314b42b281b301d5175e2dd81e30b461aec84e95150c120bc22eac5d70ad21752327c5bd2a09000e00186ac892b000c24a444980061122319c003296d1886001921884b3000c12c45e1800617820d3c003034d101600184048c3b000c37145f58006504a2e9c00319f105ce001817282f3000c0bc459b800653fa2c9c0032a25163600191d082cf000c0b34589800654222c3c0032a21160600191a489e7000c6d644f18006474a274c003281110a60018b4487ff000c93543fd80064a421ddc003250d08060018200870b000c86d437b800644921bbc00323d90db6001919e86cf000c893436580061c4a1afc00307750d76001910c86ab000c40841a18006068219cc0030dad0ca6001907e864f000c319430f80061a2a013c003004d0bc6001858c80f7000c03d8ca102050b66154829b1e610b1e5bd8e948587078c50e42bb839210a2019c597006507d601e81f48573025ca3d42b7807a237215ac66109e10a86349950684e7000c14f800922c509c619c82c283170da40c5426f86822cf2136c739058d07ee19a93e683e7073499c41c3a0c2451a0dec375115906a611984e882eb149c7a24163838a1d920aed08f2821030e06c90868037079c0f1813d027e223450a8890803300648bd801a80a706cc197401b8ace0c9c0f381e50032457402980c3113a057400d82d5113647240b18367111105760f381e5003245741b240c383ce079400c915d06ca48ec138405381860574137826d00a5057600c815d239220ea0aec009058222ba061c1e703ca00648ae800906fa007c008815d0e8a47241c3838303f620ec06181c310ba227443988ab01a2057c2a58175275a058c1a5889b0ede22ca0bac87303ca36bc05488a282bb057413581e703ca00648ae8009003e00440ba80c31086164c15c8dae82bb07940ae836d1d1609ac0d4923b061d06a60f2815d06da3caa0bad1c90031057613581e703ca00648ae83650012221415d81e51e55014e00481e303ca3a6474582a11ced006e00481e703c607947998f4d05423c0a00cc00903ce008c0f181e5002200641fe81a902ba014c44488b503e605d400d88730b360dd409181311c1d05d600c83fd00a600240ae81a9111207cc0f381e3113a0d5416a8f0282bb00241398637035215e42c3801907fa18ac0f381e303ca05740ba801b037a232c43b888d11a6226c28b8377057e1cdc30a8f0f1d9e086c310415d8af2161c00c83fd0c56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e67ab8ef51eb23ca42fc8f5a8fe7016494c80d70fe52d1e2c18c76968b003c8a24b3d939e2cee2e589d0966b1804a7a428b81663a7c6e1828b1ed10be67ca8f4f05f23872596cb7315ae172c5ba4b2ba65604e2592cf9506163872591cebb1fa63d74a139016963b388475182f51ea12c4635b8159034d1e861a39498811f107c047453187c614c2092c1c5024912d629484b486771cd419d40038032000a0bcc01902f117e61ea85f88dc714843d0462187ce1b8a1b3d2970c4109662b9825884eb02cc13a420180320802167c01906cd097e05982ce81b7036c12f41f5816607d2225c3ed08950cee19d8dd4961f17fc6194b0382d23032328c33d28050a3e14786508a8317ec2a044f183ce13c257dce151d2e2b561868f64958f11449fa478d8f1a2c4a3e2c13915aa2b1c3e24af99fa610647ee40919efe3cb47c180911df92bde6e1841f1f0514ae3f4852b156d2bc615e8e0895df374c20f8fdc880f3a5c6dd8f571eb23ca47ad808d080d2bae18383091c81249605989251ed100ce6e18f751f263dfc0198f8295cf2dc44be846716d52b9601f930301011cb6396901f086237ba56dc02705bf05b416f4ad59e7e40447898091201d1f163e28e8e959f3dd474f8ac7810a405a561ced5042a3c4a53acf7d1d360c3470c4a058cb62812407ca75101d06160e28184956b057c916497f86120bcc7574931865625fc194492fa74e35f22f9c5f31262087c4974aa7954e432c6e44aa7886e10c47bd4a8f8452352a2f9c5f3083a08ac10a8d3894d70c241778fc08b0325fc2c045018a0612dc2804a39a736092a48cc919149d24765348a39123a29aa540cebb09023f4a53dceb71eaa08ac6af42df80320b7c1b141838306539253ac8e3045221aa4fcc9f91ead29867ab84311b7529666108bfd1846246c5ed4a4599861064662452b8a4e14ac64149fd93fa29ac7358a588d2735e47238ec905ea3e9a274c4e9121d150e38886930a8528ce5e88b9d179e246c5d148cb919630ea16fc25d05be0d82518d2c30491289619384e0921f027413443c3921e353477f82191d41008e01183c28fd3156c3f48a24945b132c08b849e893b045c24e4a258a92146c28e8aae82ff05fc8ab43c98d2e0f222aac5550e650a0609082809437040c24a88f29413161ca854a058cb2047a500c5872709240e2c3890313ff1bf439949f99d72085478248f98e4623e24f6c9d91eb902ee05a80bb004d243e4878d3d042a34b24eec8e1299121e611c822d1a5506260c49042810b021443c49db9eae0f547ac49d99ac608ac75d49d78c324aa24dec6db0e65085e11782171a7526ae37a820a92db28549fa925492cf02d405d89558652009c0e08119065d027e0b9809e91c7238c4aa8d9892bb29d45048b0f037a2c2a453c4a90a923bfc7978f851eee17e47c045199062229a288c50718b231342888aa88a0f1464283423b847635924abc0b31eb90096012900f07b640723e8c0430fa125564718d9a928736946c9478b9d3a3bec10b8f5a8b6316c43c59230928320a408b84ce92633c7478b492f9af635ca3e2ce7d1db6024476e45f9883202462fc809108861f149b4492d94260d0459d492b9eda351c1f28f669253019c0b349259f260a3474f49239f220f847ba492188921faa203c5f9080d247648d8a309233294451b891b145d21ae43584310832370209cc0b3027124561dd93ba921303f448449138396255a2fac4d10bea151247ec33517f1200647e8341100123f647e8a2c921f08ac10f8e7e8cc74cd41e186628dcb1b9437086fa921b20fc873490981f620a418748e79212239c5314909824e04a44fc4907899e0894531462d82b218b2210c421206d241639787250d8d178637086e50bc123ee39488fa9207161c3614901a8564122442c059110918ae0ac862a8b1b02d42c648fd866e289247dc60d0d3923e601f8099080a0c9c08b84e091eb169c3f0862a91e7211c065414d802a05320c2c1230309232e5ff88cb17b923aea398a4c80c7018c22381c08d8b1d2436248e98f5a53ca473c123151d237e64d8ba117ed237696882e491b71a7439948d9a0fa0fda46bc57b2281234e505812314ed234604b930c915b3b0475482f91c011a7e05d88ac8b0b07dc86144d581ee1352107c6f5041d09c62c282710fe115562aa869f05e11ed63da88d528823bb2466c58304cd232e48d8c388347068c88c48c98ce2399a463c117226d2316567851b158d1a76350869d05e122f687988bc9187069c3f548c18e820a7c00486b70332112245fc6070e6522f623993f09177011c93248b98e761cf461b458f8d6e1af4399414d803a053226dd1ad0b1e298a0a7c14f1ad1018e03184da916f40142588e46916b04049e548b3812e14ec131414f829e391a458c7410e1522b6107816711530ca40e04285837606d40cd427f8326063c0e040b3915209fc0598284915708fc8aa48a984fe3b22141c72b003200fc07e807309d213cc1b0427f850609fc0599008914f05340e048a58ace417a44fcfcd061a38da059c287016522766b483e5200d0b7e16f82f09137161c1ae488f8e061862059c26b111e02ca063c047018d0a1e8e48286913318641784895847a4632447cd590191223618e92c291171ddc1ff4887aace0e0a182c3051da10e8e1d19368910b1bd41084881908e) (ReplayFast.packedGroup 6 0x493440a86f70d2200ca561c77d0ace202c0144abb968a01043de808100aa49d4229480ba1124c9c13e829b29c11e363e28c1c876f00a42b383b705160fc47c88dc31efe3a7c97b8f930b5217fca498b7a85170f4c3e88f751d3e0a2c80b43b7866200a4034878d01e60fc49268043143a01649fb9551010103ce2b383b7077a111c6688f911b8648dc59e85cb01e629346448c568f1b159c01490891f22287409c878d10162cb251fc4530086440224dc49b12df2c3c01948e3a02628fc52a845f14cd212e04080591439210e3228f92873f18641cf4821a94a2c52405c80b0539203e62f8c67037a2aaa405d115231a472424647cd8fc252423e2d0f31016273a3d0c7cd08e611c44b7456b8ad637f41818e248e3b41845fc415782ae07345a644eb89d61b1e2ca932089372fbc7c6849b05f1101e2038ea2891f27e458d441b88365242014c5670051083e421820e830702cc247402980522ac40c144f189e2519c973457f82261ef20c1c0290afe000455d8183253e1b040c180290d8e1c743aec5a9163e524a363c0290afe060c94f80b3222a46342b8857b29260a747de8b72830700a42bf80011576060c56180290afe00040c18abb0d8e02cc37b8cd101a61a4414e94e08d8f00941f88a1d161a2c1c2328b0a830700a43ae80290afe000455d802507e244548c6857b23922fe424681828aff1b1c01487d115764a7c7c88f7f1f062bdc68f857f0886172c62346c790d600a436385ef07da0f4c3ae8e9f1eea3dfc7c18efd10424eca3aed11510291b1e43580290ebe4ec488a86c703ae1b9e2ac86c08d8f4fd40128abb07e22fe2014c5670eba00a2360ca1d1a3d00a62b38028809b46c43bb402980520134a72829d05b1102e227844d249a06d40df840a86ab1d2434c87a085b302cc5fb404d810e00a400083f1009a176400c82d90d6a1aec1aa42d98052000404383f1009a0b6437387c5168a1b1c3de86c122511b9e226872515cd1b1e363880f0dcd1b1e00c83f10d8e238c2ef884b0bb2150461a86f911361ddc8d882e111a92b0e68f8ca315851f16014808700020fc402682d90bb22d1400c874920f61ef457387c50d6a0d560ac835495cf475422747c580320fc436385df10960f4c57386010a821f12573c5d90bbe006437d86f911361ddc8d88ac785c21ed2425cad10f2a4cac16742d9809a021c014800107e22d1400c88150aee1a6456382d90e92201439986e510952b1e043802900020fc42bb804d00321b1e34c8749068e201456386c70cb61bea026c087005200041f88b450efa0064573804d00160164618869105392b9e00c94e50b424554348404d810e00a400083f10efa0064026869115ce113414e84d295cf00643be808700020fc434880b3053a2b9a348c7170fee20bc3e583ff29ae1d1441f82970d221b74134404d8102010405991550b7616842d18b810d9a0a740264b81a6321ed2014c56700521d76021808100b24a7c3ae8b6a96f32dec199833d100a28ba026cad7067a2862019d071053a306a014c04d010e00a41f6803296230cfc91b4029809a021c1e983f100b6020401490711f263dd47c88f83221e42bc9644afb8e2e535a026c567009927e619e8a628f172e044c045b39d3e405c7ba44079c420c347ce41eb8e1223d2026c86b16f6013419e81dd927e293423e8a4a809b21ac5bd808703d62c441f885d907a62d142038afb00824d8c3de8081094201343608f590f1627e46dd8e971dea110c2d983b9216e0772360c6c120f52bee435801916f217e46258afa96f3168435f86c111422fbc26782f921a62b1ca244407810e0fc42ec83d3003201648a98b7915f6101c625c60106a92de635f931905f12c460f58b7904d621ac04383d30032016c1f6808100822dec74f8f91143a535411885c506aa2c8c15081ed08352b1e34c8158874722845f741ed8d7a2c420f5c86b010e0f4c56383f10b42455474f8f751efe3e0c77e8b7b03da07ac1d14ac790d6021c1f68f9116f61e345638a1c96f3021c3178b7907e227c4a954b798c5e21ac04383ed16f22dec3618a1d0d3241f2361c62f0e8218b43614b79a2f6370c7c88b7b18362de40538b3c989310dc6e1481190221b9a58fc57b059a46320eac6b109ce075222bc46d08ae2c7a622cc210df12bc67bc84311b8d1b3e3678cd0935b26b4609481190222bc49f848d789a61df4568856f135a235ca8e4141998a10c40a042218442331421e8140987732e466842a1854218ca61ac3f10a821bea2b7c56f249930c6269859b15a130862bd85730bd530764e68c4508d2317a487c169121d306e5b984e716e12e065c0847d1705304e99187d92599303e6e18f931f223dfc50e92f71d3d3036397872b0cce10a25fdd0b726a12fe67408c1c97ef25f456b82c916e51fde2be87f697eb128c8204bef989a272423e8c4e92071d044814bc9852e180437c4b6b943a1b9a4f8c54129ad26565b58f788f7726543dd49a1991e509a4cfc99f057e0b244d0499f93e60af45ea4995932a0afc164899e932b2f4c15e89f090230afc164899508ca266a3ddc7bb166d1b9e9ff945127fe1b9c4084ba18852114a5bdcb1512ca11f45894871857a0b245d9478da46e1e3459e85cb10e12a865558aa108ca2aa25bccaab0b962ab2316c5a70e0618b25b5cef904363a6a5aec5712a81)) (q (ReplayFast.packedGroup 6 0x78c2b38321051248247de88e9031210322bcc4250052078c03a833306da03ec07e8115105221d2199c4250666162c1cc80b30c5e3ef42bc43338036078c014842501fa01d42c5838907321c942e8929922820ccc2b8857d0d0607522e8c02901f61f44229803f092a18bc9d593808b1700a421280fb01fa01d401f834d03c6125419088f28af3268456f4425805200fc04092bf0036159c014803f0102015402c87d120f61c942298b6a85871cbc47d401b80360d3427c82c2870b15c48b442c380360d34014803f0efa21f200dc01b005200fc161807501fa03ec05b801922220db419487230e4a045c90489551292030c33e83f08587006c014803f010200643be8329168a4afc02a803f03a645ec83d883b0e461c949ea859b05ce160c2ba82690849006e00d84f90d11006e00d80b30586002444482bf115d0b0e00d8029058603ec03a803f092a472431781f7005203ec07e8075007e125442e84d300f615e41c287648af303f401f8027080a211c1908a4503050e160598a730ba22b7a161c029007e1df45a28c30803700a4344807501fa03ec00d801f9052217400c80ba80370cc40148069070a078c00f857903ce162c50a82c305f2225c42d801b112219a4341868d29d6522c44943858d1201d4014803f01f612540fb868900ea00a401f80fd004e101404b8847063e0c941c2827b163a054c59643858c5e18b417c433381f603f41c283328eef2a3415f8aaa8ecb02cc1628a208ea311645be46cf822a009a348d2bf007e06340c8884e8d132b9401445c1a1a61ed22b5c31f0f69142618e87b4888f02cc1168480886b05643014431905204da1dbc9e106990e7e17287b486671fcc4a64289865248240e081650a89045608c8115038109f61d18416846f0ccc51a4231867a0cd457e4221869a075210ec58f2a5507562b58f5c836f06dc6df87651eed06de0db8439087637220dbcf99087a37120a0ce9909023d9a079cae10682280a019c7150592136a014c03309f205040798043006600a43be8b45186254ac297829c828303cc0198141036e075486a87d71a3e0cf452941d5808636ec74b8435086e3d7c7b1934d0a122b5470a41b7828203cc021929f0066020402c81b7076d05060a0803309f1050607980430fa24a7c01980290efa020402c81b7181e14bc40f952916f503ce01980f3028208840ea950d0e2e1b3a0eac0f304422a9c0148033028208c4144877d0ace1e840ea821d0452493475988151d050886014803304420502118d455044354ac420414182821f5c11080f2828303cc019827d0462000492690d50f4254ac0a09455046e37b20a0c48d231a0502118c0f300662984578839f04620ede86a87a0873f364c2188e9a85171704507420f8cb61a22079c0f30002159c10787d715ed083e107803300520edca868cd10e2e32da107c0f3000202cc2b3803307e2009404380e722e61f5c39288e310ca0cf459140f38ace00cc40584410fae006404383d301e60fb492688150ea2083c3a485df071206d42298429120a196c5bc420f8066202c3eb808707a603cc1f6924d102a1ddc3eb808707da493440a877d00321a42079c80b006600a41e983f100b6111414580f30e9244841078776851700a440583f100320efc222803301e61d241cf86c881e70fc4014880b088e33442b3806905162c4407983f09017159c0148b07076d1dde8388ace8ea33d5c74b8f591dea1b9e5fd93b28dbf3a5c70a82f51e95181e3a289bc844300a4844827d222a33440698cb9264e15ec5538ded231a02cc325822105362b7a13ec02921121df49938aa71bda02cc325829b131211745be4033806609f404393b10ebe159c0eb855920b2534461381c28513000470b85a1154d09f601982890ace0d1c13e929f0c0e4ec43af911503ae4a64373460780861f4494f802900321df404081d500aa202a13ec289068e159c019802904fa4ec43af911503ae334494c855901a632e468f9453264e181c5538837044109f614483470e92159c019802900321df43d081d50ade09f494c884b07e21afc35c85df0bb20e8c178841718661b7c3a888d7053a41ec37c870d2746241c112849b1b52048c90747518ace22843bb8a6322f629d424d84310ea1212e00083ed128610c44ca480b88a621bc61287ea8eef2a9c37c83f08c0719eca4842898052159c14493b10ebe44540eb8cd10ab232e468f857b0e2e463450e42898ace00cc01480190efa0754144872d0c0600041f8924d102a1a42301cdc308623dd2144c7a1253e010c425427d80820a2455d41d5a1124c9c13e829b03a900ce01980870ebe4ec40eb85590ace1c72019c0290066075c66880d30ace180a32fc7770c31180e3af93b10ab2202a1d1c603117d013632f82e105ca013426940338066159c1d18347076e15bc561449b9572254c23e8ab6874700cc24d936311861afc1f783a2918700cc1a3878d0ade4a6450e8b7a893700cc3c6877d0052126c35f83ed07de2aec4b7449b8f1a0064019802910de126c3e88a3e90df180c31e88c289371e343be8019006600a41f8805b088a0efc1de80810082126c437858e806700cc2b380290ebe4ec40eb8559160f3344069880a8067159c0198001076e2bde9268ac396f621c44e782bf13250ede2b3878c806700a41db83ed0e2e30ec2b3877d1586) (ReplayFast.packedGroup 6 0x3e9c17b8ec88e3f1ca43978554894b129480c470b8f6a434c112460996ea0d0450c45038c3a140a26bc8390c12135a37bcf631eae3a5c3f18dba8ddf03d407b8d0689af20e426b46c1801e3b8a33ecd630cfa3f4a168c2d11fe61bbc7f64691814226b2344c3091fb119fe0ca919a8cfb0f647ed43fb90da0fea32ec12d031a1c4c0134651838e251211bc1cf039224ca118c2370461136633b867f05e1115626784d908a9186e42380c48933197424c460984ba0bc226ec4bd09b918162d2954e8bf3186c0f745f59fa6405c75d45d3959a2b7a24ec5ab093a4a022e8ca4d0b8724fc2348a468b3716941da40f3a1aa03ca247c11505c9105620a90b087f721dc58543c58f422dea155c3c500cd099683282ab07f63dc211acf5d04ca3872111c9ed091e27b411a82228b1720fc1784217842e52d22bcc5791afa0f846b7457987ce0f8c80e456b884640d226bd1b905e1115626784d109ae1e7a19bc7330c9e1a92136d201226907a637d86050c1220d20b7c16f07ed03ce40181e901e609b419b8d6515bd0cde136880303d203cc6b28add08e22b5a136c80303d203cc19b826d15bd0cde40181e901e609b42e386cd101a20f42dc8add15b211f4aa8895e84db1b348aa94b483d309b440181e9066e0cf419f8a6c83d3200c1368337067e0cf453481e907320cfc63841e9900609b419b833d067e29c430a81e9016608ec59f8ea4866f09b40f48eba84db200c4ab94051006255c1368a112a5624b41b986150cda402c47a900884db200c4ab8337068209b43a2917308fa25c2136c337125a0dcc30a862f08aa19a413688fe8a3319a48f4433796660d0450642318462284419b8a0684630d04118451785f6391a199c2fb066508be17583031f81088e6a5822f1d3d085e10b822289e701848c444df8d761ad41ae86190e3d127e28b89e4893b13041d64495a306429483e84dd09be170c6d0448f951e34aa079c0f3067a0cfc51144558ca2185482644258b7217aa176c2ed1d29088e1118d2a882b1eac76482ff1dd9103644f8eb687f70c0c74c43db822a0b9a155d0651ea90a869e893c685134a2c86987d8846f0cf419f8236844310a422641b985ea3e920c7cfbb1cc20bd47734189916e3fe2065d051019505d623a911a819723c481284371bbd02560ba8ab68123116c63540878252049c4fd4085854216f4481407b8e061bf446d40758c825212014cb8d08be2df200fc01b010e00a407e89e1003e159c00d802926ea1e9c02d803f26b617bc50e80751f7a2c54598846b1619007e2b3801b00521e9c02d85ef007e4d6c012801e80eb3e447bf8a1d07b6534a00fca1d29a5006e00c801f0052006c03d80fd01f620a403a407b803600a401f86910101006e00d802900f603f404281890b461fdc206407b805200fc00d8085003e01ec04886bf10f90246014803f010201545a2801b010a168c00f807b07da0fbc38b87f70ba62e8404886830d0e4afc0c98415230a127a048c01b00521fdc01f808100aa168c1f7884f0d0e4afc0c7816b14590216014803f010a03f404081d3257d0216014801f00f600fc2bc8085105201d43488026810b159c0148579003e02141558074810b00a401f884f168a53542bc801b003e01ec1f6803f018a41ec42f8725089e166c408407b816e1df203ac07506d9007e00c80290122006c04281890052088403a801f0af2006c04280950bb2177c1f683ef007e0fec0fb88f3019610140dc8097089e01ec14484d30e920d54a868519106e06b430e849c851349f41e988a105121d042c4848f0bf227c4385407b902a188c482807a87f702ec155c1150f690a262a388a684430a2404240958052024400d8085012a062635d86bf0711025600c80290d1203ec03a8085012a006c93e85d90bbe0fb41f7803f1282009c05d88470312134c1aa950d24f61ae4098835d0be906264a090c303121e242124189899e487486982f8812b006c1f78029007e078c02c88150af202044a0802700f602541558904810b00a4042809181fa2b92042c01b03121fdc954802915ca01d400d871729ae15e40c486f70fee0fb41f783d3007e15ac00f80910166134c2b38a652aa21d948758221069a0212110d21d092a286c4638a870372115411283fb1cb90246279937701220882279d3b7056613cc17c4091892a032c04c80908af306ec07d87788ad7006c01486f7007e01642bb88150102035c24a8a1b0196188c04b81a283131a2400d87f70312168c206d1c90d05062600d80290e2e535c34480fb00ea062437b83ed07de0f4c01f8941004e101404b8847089e007c2b3809101661034042c08515b110362b5834c812309ec0484189803600a437b83ef007e01648aa88150102168c06b8941004e01ec04a872505560e2200dc02900360624206401f81f603f400f442581960534479440d805200fc040801b0e9241ec95f43799af23f1c76483338602391a144c77d005226141bc418981fa27820b7c16f27e9006e014842501fa0e041a68189003600a421280fb01fa01d43e8803f0512006405b856712aa1cbc22986c0851300a421280fb00ea00fc144801909290a2600d81890ace00a421280fb0fa24eac22786c0831300a421280fd0702006c212802906661d742bc803f0fa2078c05b80fd01f601d41b6811710fe472405f834d0662))) (q (q (ReplayFast.packedGroup 6 0x5b480d417d816e0c9ca9b417983b242cc47c8cca815f005400f834b00461f3400a801f00b6008c0578083001e01041a28b47073d05b61f08c2e815f005400f8023068a02bc0b6871f0f6905b60118015003e0d145a3815da0ee1d72057c015003e0d1403e821300b6008c0578b470e160f4c531856704d620ec3da812305c60b940b6849b02f241ec14a8652815f00540be81110eb9028661585cb1859008e8e480230ace37d2042c6ed080a113a011c56723921e9c1f8802300ff189431380190109008e2b391c90f4e02bc00a80750032008c3a1853d16c654a42af908d0e1206cc0da801f042608f403e80a1082201fc0628cad29a901fe135907880eb01fc00f4023877e0054057801f0c4e189400c94e70b7a005402d826b042608f403e8023052a05741e885b31eea10647c140238b7a09ac14b802307a241e2011c72f00ea095c0119334877f005400f80150636016c03e84ff077d0c6e11e801e815f159c05740a180b61894313831b014213d484340af89a247243d340018002537490880ae8a571c0c3bc44d1802a000403e823d0c4a189c26882950a5616f40ae80ae8a570054000807f09ff05d400a807f00fa54bc8bd80c489a30054000807f003201f411e805b0c4a189c14b83bf0e5e02bca7382570cc601d21dfc0190c4e02840ba431b8e021c1c2aa864f0635028614b83bf24220ce4050908701ba1bb416f92e680bf017c96142af933e2bcc59c82c112e50056157801509a20f4c40544d186960abc00a85a107a63c32159c2b3088b06d4889405fa11e017c0328571281d0abe2bc801484e735d417b8d5482bb0abc139815d0e5e008a00ac5670029026e07b80f51a11005604d85a1002a1be48e185fd0a56026c00a844509fe2ac437c87e122221c8c0eb85a1256a00642fe848d017e02f48f3915b21ba0fcc1dd90e5092613443e9854702022104773452b906e1a0227fc4ff088a0a5404d80150df217f491e85a123862d1c2a08837068a1f8442d45158322197227fc445002a026c00c8b4725fe1504a5781ed068a0e7a26bcc630a2a3262080c54701121a143f4852b02024fb44fe440ba59a102a222c09b002a2f221e8c4450c8500563a283870362005414a913322f6472497f809b012a1adc1e88347295e2b1a1e8c4d7105d02563a2838703620a5489991c922f64bfc0da80190c4a0d141a5823f295e0b8415687b50e121bf441f863309b2196444784ff015e02547c740158e8a026c00a83d10d6f1bf448643d1813600541e880190e8a472438686b70b121e9a35bc7450eca135e2dc83f30bdd0f4600a809b0e8a1c0441f882f068e0a5c3ea91c9031f27741e2401581360d2c11f8015239216840c785dd0f4d063e3a28387036200648bd86250c661d9419c84d90cb6196404484ff012a063a050c019259a028456d401580321d14380883f0b42212414b8387036a06c48e4862504d60fcc42780150d6e4b3422284d6802b20fc00c85a11116155426b801507a1213e9088174908b1bf4381884889a3528426846b784261adc84347d5a26a0aa441b47a18faa4b3235bc0af20f114a60578f688137159c04d451d90ae3bcc98f8d3284e709cc156417983a605e2284c6b706d23052247c2c9109d0406462851d0a52327a04dc87722221c948e48b47091a006419883f9020e0a5405f9119013607b408082491a3a2572080c50903ae21140dd848f0f69026e8888725052a446405f80bd0e46075c55890c301364db408691771d89026e8888725068a092483b809b052a02fc88c87a0813743448888721052e433c08086010136518a43ec1f1276921de1fc87a78f4e417423a8471137d21be02f93f48fff2e840ba47f78fee1ffa436c3451461005600a92e690bb2f946308c051236318a42dc2e30eb9214e1a29436909f2a4c15e8a7e90970b2415e8bcc908339841869046907b1aac0f6483b9c0e120472844a39f16128c7ba4031806200ec68747a18f86084238ec1010f424f2a367c1e5054e07fc12b86ce8387070c38e8471184d20e605c80c1004d143e7ba84811d3d106e18e92d283db2d1c24681ed0835141e32f8686812b141c28780948f1b113c22680e104190b3e514806b15d9017e8478065059e017c15641758f1a22f40ba481f8c660ce433348119b2612046df480d83fa09223d0c12d025e245238fc9b521a6133a257cea11f2e08cc6a641ed83da48ca10cc4af0612361410c8f26895f0c24119821b1a810bce38f84af05e61e8473982271d61202e3ec938e8fff2abc1b58a9682eb05d44ea845b27e11fde1ba836918151fce4f7847519391bb606e86ec8823111420847a79bea418c60f440f881e1d9430383bf089a114c06e881e881f1c9420742078032067c8338eab025e49fc103885287af1c8c1eb46f58dea18ca38fcd6b095e1e9a270c71f09c11f662d084248fa30c1c1848e568f57003495547658032189c2a4c3390e19149e194832e8a231b6c3ff44af85de0c246ae82331f8912964c18511095e1292288cbf52041025628380950a21143e288850f0a4e2b02295c52b0a910b5e3b282d68f4f34cc77982271d091e8669982f31a451e262d3862507fa01ea3bcc6770dfa193c31945418a821be235bcac906d62a6221ac6b708691d964bf8eef05de3f0a3aec75d0eca0bcc49a47659f820bbc776475da016) (ReplayFast.packedGroup 6 0x51fc562443f953e2a742388a9a887338841f28d12837306e476144218872108221dc43b1bc237dc21c8df2887710fc813843b209d10fe21f843d204513862ce947889a352e443c892e896f356c69882f71b0d0b96246852f05c9129e6978d848927538429b8751171910262d592b287af0f5c9f98a0c880b0714328438d84ba0a62195c32b14e50cdea8b823715510b96204818e83d7006400082e503d6090c19b84a7071a101434b86c2880b169c47a86870e0613821c6c33705ca07ac1218001080a1a5c1c64405894e0cdc17281eb0486000447a83f1080a1d0c2af800d8e12003219bc2e506960cdc000849300190cde19b82e50002003433b8345096d0cde172834b000218c41728345246613420f5c2e503d617941fc41eb800200341f98337077a07aa270c5830cb2506427041eb83d623d4381855f02e90cde17283f9001a006400083f311ea1bf438183450f2a0ffc19b44938b4e124a295c1fd24210c36689830d1aa113463ae9077079d12de5ae86a50c59129e172834b00190b96172800113e1124e3ca868685cb007c1fc42599a9203c46df41b396a62e145c3891b16b5066650c8b7116ee2d445ba83a716d9039604980e4812b0cac1b98a8280ff1a840cc407d800218ba03dc00b002e124a031c4a71fa1014e2a5854f0aa231ba000c2592a56096400080630032014c000825900c61c0c2d38567070e06d4100888f0c8205d2029c6fd0c4a230400a87030b4e01f403d869d0f1217c417282a900a60e1a03ec6fd0c4a23041a6406384b254ac00082590e06005403f81b304b2005400087030c4a00642b38387036a01f4268823f07d2025432d865f00c6113a03ec1b304b2005400087030dfa18942d38019096e06841da8733001601f442944b78032000412c85670e060e1c0da85a70cee14ac3ff41b384b2000438186b7003200042d382590c4a0d3434e801f002a1c0c1c381b3096e0ed434385f100161f2225bc2590002006429583f685e7007416f826884b3000412c88030f990b968f7829684b320f400041ed8e6a1bca0c7c2c70f5a2aa45648513158103b66b4900704723da2001cd5304723eaa000c00d0032063c00086250c4e1d042a980ed1412161c37d85550e1a005429f853310320e1c1f484b7036206d433380032646113c0ba4003852e44cc9804001800217942a088028003006436494f7000216a41a588190ace1d245a3848d0006007c17289ab05e5063e40181ed0c4e159c00a834b10320ed400f800b04b254640c7425983da189c3128258886b08b411c8d0e83db200c00a91ef166a0a5a03fc5a900321afc21a81ed00fe23b2179c2f3078915fe312889a8aab161c36585d910f5153633b86fd0e061bd22a4c2fb0d11140e3ed877e8823487c17341c3a0c2070a163c6e3082103b63a180ec81c303848ef41e783ce0b1a280c1d10d3d05fe05f817e89ff07444b344f58a9a1a2a278c61d0a010a0e07d828289af06c441244d18b4213262ee82f089530b9c9b682e889270f040b644558d621036a0d944c86570dd41b88ae2861749d40b6419d82ce06720aec12f025a009a00dc32b1835003600c801b0c5e2d741e78745081a003457d830b22f20fe2006c3cf0616006c3ca862f001a0572206c5a923021522006c345212244e417481b126ae4db4899800d248108de0e6823686c71d14744432b8656139c23989888657261c23a8b8c8617006c6ac43059d56419c494819c81bf48d4101872f0b01006e06f912900350b9e173849306160c14701430b85fe0bf470542e7881a2bac760830b1c01006e1b18567003600542d4852f0c52470c3008297008e0314049832a80370b9c1b187cb0ace006c11d83c486c7037ca9542e781be0b9a195d08702e90b9e254952b07061c8c1c081b305ce2d1c2468455052e01f403b86010df2091c10884f106550b9ea958b4707061c841c081b125fe0a541b182e705d112a6a958b472362424417182e889371fe41fc449386020bec1818e4a88ab2f2412542e585ca0b7c1714419822a0b8206fc0df079f0f3c18994471c0d0f5e9f9823681bf006400a85a9269a0124abb928107ae04b48bd852f168e037a208d45f09ad0bce1798d6a87af005402483d725fe04c21ebc0150b520f5c207c6290c020a5a202c3bd02e90f5e00a934d25020f5c3a2840f02e9008601085c2879f391c3788ec8861b0c3469042598032280206fc3cf02e9000e314848d168e096406f800287a311449fa878c879f1bb42149086879b344c71083df1c350efe6fa87a6804b0f5c40f4015802a0004011c243003d004e0098ff88003000401283bf004600042b391110e4a55440e143bf8002009401185670f4d0e7e3e1922482fb003ca1641798696007a0b9c7f308e211cc4f9416d8dda114a080ce43061a3ff2057cf7909023a8a031c691052d008e1f8800180c616f400a80af00ea537432088950046007c109807529ba5514a618725216617ec395805b04d61aaca4887eb0002248c2d984a910d6124c1b6409f82e6140a031c063004620f2031c015003e02bc03c802300c60d2403a805b091a1aac1e683cf2a8a030c2ff809f02fa1d7c52b857f0b81018e0578015003e01e403a805b0046123435583cd079e551406c80c30bfe027c0bc810108aa15fc3de84c9021a1e7c0eb8062820304042a390472086)) (q (ReplayFast.packedGroup 6 0x4bea134c01905e209a437082f28ecb16942dc83e90bd51d7e2ac81068dc7192c371408f8882023a3a8c3c71b06262201ac44300691ce6024936c8e630d049f4472b9ff240243f18ec88e5332a48e6829c88af115ca5d40918122310a344c5990b2a3e6a094c68914c604a44fa471f8976047a136c5bb04d91c76376844e8e1b03dc4c44709939e2cec4b2425187c6094237cc7bf0c2e4d8222bc457104110c632884308b1b007c689405580aa48922a6c04925d5146e0f1854c8803146c20043498692007a202c1c9080914060f1850089bf168c26f408590da092a01fc03f0109145602285148aa707442c644f58e7213d20cec0190339123e109848e89d307942744297853a1bf414b4537827a03dca454401839a1002048c55308e2024222cc53708e2116455944c98bc613220d9c7950c5e47bc37c81b309251bf638480750df91c2608390ef248d04ee09d940c8e0f16f431447058e02472400047018dd61bf616585c109f11bee1a2834b14b11be62d484eb0852030a014c7c700511bd69b881e68de7290449e847d14851bc64e08bab057a2c32375c567077d1b8e08389c0806b38ec84f80348cc3010c33045f9a45e11fc8d983b489cb0f9c147438f80022622038c23300a200bc03881ef28f213942fc81cb0f021cec970838e851f1654322843721060a3a36cc213003d1b1e0cf80d4893f148c24f46b7923a0d0447e46b1a85e3202251c4a31f1d15ae31d856a86bb4704998835c8d4b0b546a942d185a23f347e486eb1f951a86a55805902a11a7e2d388448d3b035c32f44b19c3a12c47c7468b8586092a01ac03504ee4b3a275c5ff0f25086e10d84ea8d13048c53c42bba2c20aea129c749068e094a343c4d306cd19fe09a85bb042d05be11f816e8ccf02cc11594788cc3016c330466381661b1c979458b816603dc2c5466187d6020a318c001297d17e62ca823321760f7c40445ed8b2a20249d0458b87ba51e226bc0b30c962d9a02ac7c300aa002c26b8191106106868ed868703421964512456b8db246a2209c56b2089100e376916c876f006438e43af854e0a62197c0190bd90c16000829c84c71c1437f86190b15093e3e88100837f16642fc41ab96822dcc160897c82df16943dc4151848e007a09bc019060904d6109801f0475044e3298060821f1314940410d827a0cd40d540d58ace2a2454284711515034e2ff8c74819f468c32e406183ae007c00c80530ca2033c1dd80ff031a02ec03089dc819f075c1c387490e46007c02980171052043408880d7069a0cbc8c484d080a7014c1d780cf161a034c06c873081a7075c32f40cf8ca2075c0678829026e100c41540cf8cba036432880190776044c0dd80d3076e104c06a81e701ae06fc0eb80fb070e1c8c3a4834d065e46240b74053876e4a040eb805313c22cca029c893003e0edc32881d706621a9c1a680530c6245ec8ee92d5026e1eac593868512b6059c4148b0102a2035c56e8263049e2bb2029cb310e761a9c506812103ae04c4415936d14fa043c08980cf01ae03644b681c515da014c594837d027e4b84716879102c204d4597465f803e0412261c4c30e7e4982261cb310e762cca1cdc1cd073605521dbc65103ae039c2b383b70cba065404487c3026220ac9b684c3021a035c07d83870e461c9419793f523120fd443243b783ae0eda201c019003e075c31883b6875f0ebc1e9865103ae007c32f801915620e1c2f787231ada0d34318937110564db41948403065d197e00f83d303ae2ac42f790d70ae252f46bb465d803e041a1d7c3d30ca20ebc00f83d3156217bc2bc4653a4f21a140124651808a01040834643802a0a72318c12d025e075c1dd80ff09ae02d445445ed8b1222c22e9c59d0b3e3f622e6c075038517167ab80371d2d159690490e28ab3007c12184f88a0f5184283453b83ae01d48c9453986625432252c4a50a720c6c50e89230b65129601184a513ba14ec7ca85ed1d3d14ee74f9355122114e62688f010b65140e296848b0cc215943949434894b527c2d94071805e01c2244cc1f137211a460b43c796ce25ec23e8b6485cb3d446a182331d290b5e8cd867f21450a8615085d2858749e401241e18e4607820ecc0490c590096012810683670764244409f8a721c42012c3cf0b8a027c16585a10032011405f80150b824db495e87730bba0f1c01282e505ad027e2e2915b23ce08fc1e78019008a027c2c2850303a202d40ca898d03ce02ec0ae85590e2222cc29d81130826054c2e185e3076a0b0c25281b285870b0c19745c38ace070a04fc5c5047e0f3c00c8045017e0a6486187c326da1a4408985c30bc6177404f8567239215140c782d68b8b170c1fb82490b8a17322e1d15b23ce159c0eb85590385161e2c385c316c118b62d283b0884f109c8084627948611c452046259556180623b8aa88203040476145fb812e478a2bac5710aea23722e6c1d7068a43bca0545c396ce11c45b245c190d200522c3c5c10b0d16f62d48014819b16f406645c188d611b45c6458796e2160623b8b728aab02cc2aa409d863e02740e0455f8e3631a430a8c648aab2d3c5b48b65142e4ed45b34439887238622a9cc6d08b232022a8c82d2551153e18e92d92625028658485cd01410f6e7ea84fd1c7d0d662b887ec813b02741ac88cd07b514fe2d585f08a6f) (ReplayFast.packedGroup 6 0x8369fa820d2aa105fe0598ea3051a3e6a012c0d90cbd000e0598003052600941598b5116e628640bf813d069645ec5ba80d50d1e1cec0e2826f275e2dc45b18b6c82ff02cc1498a1905a22dcc159800302fe035483d874b0c120e9c5b8417f85a20a4c0598b7702fe1b1a168c0250696000a159c025068a000a012c025000649e416c402581660a4c50c84d3000600945ba82d916e629940f881fd16a20cdc8ff945716c10a4e0018025212246c414991c924f22464168835f0566319c6058c6917d61cec13782d518c65034a2b90d50f461bec40985c920650ace93c91c906be1b1c48c835317b23024a3982b318090d4e93c835317d252a42b3922686a751cc48d818506a62f921afca95155a2a5c48d8aae85a30b441494353a7f62f8a159c91b152e1b1c0c293fb18050a4e0128003236242445f6856706be292c5178a37052624648bd89fb06d2057c3fa8a6305660c5e000870085670b5400c82b303e20c5c14c87a5049a1ebc1a9435f804a46c40018bed06be0ff484889cf180e2f9c632818b15550ff60018025212245ec6038be718ca246c633435f8ace000c5f68025236242441fe8c6117ca30141af891b22f6318a1fec0030ace2fb40129091074d0ace15983fd21890e9e39f80250f8a48dc23e864b242226940f88562866f009405984d316e628645a88b7116ea21f453242d9a2524354001802521220b648d8952b07061d2448c835f066e000c012909121aa0b648d883830e9254ac48c835f1bd21f1491b921103e24ed4407435f97ca27345548c610316301219bc9a508fa2f9a16cd0d5057702cc00d407f88f611844e34003803e0094877800300fe088c1e2428992a2249c4fd41ab89f2000203fd0d50007007c01290ef00061a9c1a681ab0662009416c91b1066e0d7c4e787090e7601fc144866d06d61b4c39d86af0c924c6a03fc0250032159c3a2917b139a0e1c4a886d503620aec4e589c90db64a0c299807f0c66445a1afc1ab004a0b648d8833700061a9c1a6801f06620b24526806b03960d7c633917b1556048c1b48d17295e1bba1afca4d00061a9c37487350cda0dac369864d18ae052c1af94fd03b62aac0c286c710c2316a1afc6e9149a317c4078f9f244241ec88f8761189d0cde60382c913610a261d389d28357159c012801f035643bc4b241ab962611f458a4183816627642fa400389ea0a241af8003004a0b6419b91b1130a060c1648aab180e545c0d544f586be000c4e98b19074f0b24633435f95620a22001d1c922f60a24001802505b254ac35f835f0c7e18c4862435f903254ac41b82b306be546495f829c8007000c144cb17051227441648c648513009400f90ee8007000c55882d905122c6419bc965004a2c544c291b1141629dc57f847d162643541a3928115ea1414a54428985b200944c291b103060b246338a4d1556301c0e581ab83561414291928118bd06ae5268123292a1acc0d58be68307274c49f89511362545c0918183292a1acc4d281ab85a620120c1c5050a464a044e64003830600940d58741239245ec00f82d9236a159ca958819066221340018965141629dc57f8b1311a62bd42a5881c8007000c1648aab180e29345f3806b06d21a92001c9b112a226941b482d50005060e0c181ab98ca2c5c16491c913a1060e012863b0c7e00644904025804a06ac4e78871162a060c633856718be0a2455589852252319419883450cda29345f3868f0a6d0a264758bed18c9060e0d58025139e21c458a81830ace54ac8bd8bed18be0cdc5268345155631940918be70e7a062c8f48705180e19a413c41ab804a06ac4c982c915d20a245db85672a5645ec5f68bb1144e0d145468bb504de2e62144c1ab004a264c1648ae905122a34a7e847d17610a262b38bed1762289ca398bb483570094160837d0c6e0afc4b281ab12a22fb44e8893f0ace2734a39826f13a60d8c4d241ab804a45ec4c294fd2252274c4e889cd068a24fc0e689a5074e1a3c48d89c909ea26c44e585350511060e01280b30355009601281830c13075c05985670b0e4f5c2494025804a0b4605f8296804b0094058c0b100ea066654d85670c4902c60eb856723262a82012c0250dc247242b380b105a20664589947315622c5a0ccc33d057e0662168cbb128e62ac45da4199a39205dc40740b1976e319c15f8b18804b00942b391c914a249e45278a4b01621c62012d1c924f2075c0128c690ace31840de8331070100968e480250332319ca39818518be4fec62d4199804a159c39d81c52392066463181230cda06141a092e118b231548fb839317c906668e481d728e609bc5f58345070105fe50c8b7528e606145b893fb16dd018693c86c6804b1bc4012819903061c9c8e494fd225201840bf41998cd60a5c8bd80b3225249e41a285670331009605986f10ee649e4335917b017e02d450c88a316ee18bc5b6860910ce1a140938e6716be242401282d08cd749e44fd8aa3155a4724557866b01121a149f54773830602fc393c77714ed1bc68e48ab10d8d1b865268a27057e282a363c1770112021c43394b0810f05dc091808714910b6e00782db126105ee838817b0d8d18ae49c8d1a89cb007c268436584261bc4164872682cf059c0cb42a783224b343d082a710520d92224c5a10d761ad42ed8159089218aa179c4e52376)))) (q (q (q (ReplayFast.packedGroup 6 0x1284007859a88b7128471e800f0b361166259811d05650ac61098001000d00ee31185568013168c0f4867500120ac2018c03d006100b601d8039005903ae29680ea879754042f7417b853a01340bd405fa58607a402f43af910207041d783ca888f319c23e8c62886b4acc2b892b8851f4bec8dd828e883f20fc32783f4881745ec03e400d801a01f21ccc5a104950e2602380c9018a0aa465440218ba2008452a845d128d0d7e926840a867f02cc324870c85e7284c9368a0e858b18c40264281886e000a069c0d3040900d620f803484fb10bc0014277811a167c13b853084e308cc179414383a6050a136c0891ccd0136059804d006609f49dc404d84da0134059827112be159c23e8adc84e301342b380b304da0b242738986809b007c07981d70d3a159c0598271009a2b7413ec25304d909c613682c50ace02cc0f8827115c22b7402993b515a60c74349427184da159c05982bf169209b415f93f509a602ccaa88465168509b60598adf006602cc5c9856704da2d5c13e952b22522e5406a80b3171a072439e8271144109f61368033069909b62b38033016609b45c9833f050209f421a4281806602cc5c9833f2a5644a400f8b9501aa0dd453d427d81662e3418e891712b62e5438c80d484db02cc1368ad1241a159c22a426d816650a405981d70ab6197c06c849284a711c40014215a9aa082e9568874819b084c27288030e9241ec01986bf04260334a8c87c329a90336109804d803e2772019c819009a033431e8033143a084c83e87492a4a0e1a066c21300662874026856f041500ce5588019009a084c00f874903b6177c2ec827d0e5e18e4214864120f6033435f81a70cb600cc044826d0429033613e84d31562076c02680010e9219040018213003e094c1a39135019a2b9c3b285f2819b03343a4907b0002007c1f98cd5053909f60ed85d900321d24140821f04f90a060ed800315620134109801f0e92421c22683d1036a1d941c481eb0be509f60ed85d90bbe2ac400c804d0e92084c12983470d7220dc2b7839904fa1b9456892cd2a5e0a6a129c04d0426007c129856f226a085a10fc6b507460a020edc9e103b62ac41df404d843e0d1c1af8213003e013446c8a1c809b01341098435803e2382026c21f0e920d1c1099519002e013483d87c30d7e1ed210fc74922e643540ba4215843e343c10a8d10886310d431544278ace05d21afcab111490d563ac8c3e805300a49f24289956200020ccc13f286502ee0e891c5003202ec0cf812f033902c6213835514ee2aac0cc8aa501620a221aac56706aa2aac3008a9b2a4e0d7a1aac35512a106660cc8aab0ace2aa4218847d12a110c621887251476159c1af4431a16614ec1af4427955a0d54558895086ab109c23e8aaa854b0a940f88354884f159c5544421805e0f4c05987550eae1d343c182b703de3f4c2b483e91fb601441dc845b0005106637e9118835b06b432c8c4081cb0174072441389623dd21ffcd1b1a32111c68743fd85f63da213ec7330c3a09f2060c02f2919012e060804a879b142c24f89e90a1a27ba1e3c0031eb90e9e05685c4873300040ac94d70d85087e115821f1bf10d7e22c8aa086a711640918a52866f406c80b8ee685ef17949544009853e00241bd428d9bfa388c1468e4681d3091c442824a8117022c07441af811606ba16cc1e712610b363a883c708f211ec5c6405780ae4892156c0fb0491040e083810301b217320d1c0b3092614ec00d41838346060a140c5a31131083600c83ff040615ec2db848d041a27fa101c3ff0b464bf410182f081d7140c39180ea841b169c3818628840b16ac2ff83ad0a5e180c34f40eb8e4203aa069c00101a5080e2fe8834819f033c00041e181b2154c74841a38842109c80f41838826406a03dc20d0b7e01ea003c3d3015a448c0038f631a8a3a5c37b859907d251e40288f58800f0f4c0c183e90006068c0038d67086e34120d1cd95086e3afa003cfe9005e166433381ef000e01443c390b91b9d060e1e99455030505a6028858a828705a40cd413b8e8e329c17588731c5d046e0a183f6820b2f042b38bbf00e611f44cb40ff8e264cba050c5c71439027608d8002810f021c551407380e62ac404e80a10ab203fc32984f881ff15641cc8745058615444eb95270a0d02868e480a1013a01cc5e08ab117861cec53183410d0a2f14345866d00ea399c5d385c91fe23bcc1a282f502762e6a050c09d00e62ac40eb8089086245ec06c868517721a2c03a8ba70ace117c5df409d803e01cc5e081d7020a03645dc845b175d01ce0eb80d70862278403940798e6e49ba039d0ef001201e48d891c90d0a035c0eb80750ab2007c0399091083244541b681a323ca045c2d6820103c20e1a03cc0a123921a1406b81d700f213e4329834d01fe299415684d3013a0a0207fc1d701ae03fc3298321063a080c10288470a0227dc059828080f3035c00f8079222a429c18d84f88143075c050807521d9028627c91c90d0a02842ac82c30bdd02868e486851cce30bc06b80a1003e01cc8f2831b0fce5092050d1c90d0a0b0c0508e628347472437e82cd0e0e068a168c36915690ace45687fd05ee1d8a075c0eb091641d2154c00126e907a615485d683cb07940f44293817e13e400f8053116901c61e68dfd1c363884689868900e1) (ReplayFast.packedGroup 6 0x34c84d85a50c82007c3f5852881a702aca97804300324acc2b980d300b610d401383270cc2036406180fd0ac9034e00c955102fa05b2063d2930157159c04e829d20e2161a04ed4cf00ea00042b382bb1ed1023e0478043076a16ac20a408f82f2010c04791dd0a7e0f3a047c693011202068bd86850eb901be12087b880d302a405580d480cb24142bf406386820032027c56700ea161c18d81c324220364165804f0fad017e5ed8bdf08e22f72028c6271479013e2fd8152806b0c3c07d8114805f1a14464400f85fe0bf4733400d92ae00bc2b3801b001a358c03a800f1fce00bc3668f5d09ae00d49598fd2805f13e40174035801e42aa017d0d51bea0efc0ba81ab005e0e841e3402f801e06ac7f48fe7003209ac0068d630d9a010c1da83eb1fb600bc02780e1089e1c7406e803525fd013e0068d6307d63f6c021800f03563fa47f3826b19aa026401a8077003d00d600c8645001a358c0ae80811c7a084c2f68eba805f3d7427c8dd301ea003c7f3864b016600346b180430d9a26241d881ab00bd003e0068d63001e4a7c7e9400f9eba00346b185590166003c86a801a801f00346b1827d1fd2003c00f82131e0e156400c8001005e3f6c2dc844b077e4bf434b89e703a24a22017cebb03ea1e043a680b3073a0f549a885f5088243544dd400f8ab209042dd82c4801b3d74006800f1d763f4c3568fe8805708344168673168d003e0068fd31eba02cc75d806904460adc3c387bf0b3e003c1f18251090210b457c8fe50bfe325c95d84ac801b3d74059800f009e3f9c034800d04262dfc07b802b07a60fa42f28fdb00a23aec122802f28f2138403785991fd63fa48f784210f9a0e3c28d81b28057003c0278fe700d228e4006400f80d2013c7f3800f0056018c06794bf048a2dfc04e8f3504463d7475d8dd304ee3f4c01a8fdb0dae01940478fdc806b027479a8ebb1ba609dc7e98063001e013c7f380cf00d2088c8918f5d02d200d42ce8fdd040a3faa046c0cf0bcd00ae6e9809d1e6a023403482231eba255c75d802b009e3f9c2dc85bb28ee3c1c24b81f8813b013c7f3800f00c601a437e800110060f2c97e400f9ba6003c7f44063813a018c7f4409d9eba013c7f3800321be2bba031cf5d009e3f9c3af833e809f013c7f486450b8e01a404e83f900c609ac75d823b04e242ec6e987830e9e42d42b680e308663f9495b8414813b018c135804f1fd2171c03486cd258a3aec01782712176374c3c387bf221e426c7e9406389f2013c7f4833f1eb9013e2e38069009e018c04e83f909d62bbc1e3409d80d2013c2e392c509ae3d72031cf5d009e171c03492c50166134c26b84f907f2159c063952f08a9013e0278f070b8e01a436681ab00c6374c14a8ebb04963d74310886f1fb5018e07880a30b8e06ac03492c50dc63d72027c3e7009e3d7405980f703523aea006cd630eca3f6c028800d01e609ac75d802f1eba088c07b816909c201bc2b485991fd61d547f4874d077211042218fdd01a64b74083405f85023fa201dc4330005003e21b83c6801b358c00692c507ba1d947ed400d87a6358c7e986cd07b20f947ed84251fcd00261b69272800f3aec004800d0b46001c00b9519042616ec108857703c6003c2f381e900be19f4540826b08920422007c03b0166003a01dce3d060e3d52007c007002e546410983d309023f4c004c00d001e002425d859a8013003c2cd803b001a00241f485bb002e084492685770982018c08f81b123ce15840ba4063802e54642f285a30b7608440f1865b023213249be92ad06720982004c5a3002e54642dd8211001e078c2f383b30d761ad433a81e90976069c004815907460dec0dd860d023e1784956400d83aa003400380172a32084c2dd82110aee003c31680b3053e38f4031809d1a4a35842e993a1006e1e14236879d08de097a04ec3e31fa5003600b95190426001c00683d31eba018e0598a80801b005ca8c85bb042215dc1f48f5d249a02cc00681070562448c4c485670819003600b95190aee0fa47ae85bb04221794003803b056638f408e800d099a298c8508850801b04649268e3d00060034884898d06a5003600b800f25fe00340c983ae800f128403180070d9a027408e90531215027603182b2800f1b3403184a1002e546410985bb0aee003c04e85e7000e0acc08e91671215027600b80630942546471e800f0bca0ecc22c406380c6128400b95190b7608442bb8e3d003a003c01d81e3022e080404e8583140a05940b88267072e27da04ec4a1001e166c0f185a30b76005c108837b022e1284a8c803b0e8e3d7417b85a30b76078c2f3805f04061aec10f883529f20ad404e42018b4612842dd81e30562179c1d981e90e8e0a6c0e8c6590405045e03181df002e546403181170b4612842dd8211001e00ec0f181d106f60bc410082f70bce017c3a386bb106a53e430e84988403168c1d9917d0bca15ac1c841d180c600ec0078a050362059430d4117894216ec0f191ef022e000410186590e8d045e360844922f64c22031c0172a3216ec108801d001e00ec06b845b0b4611740e8806304fe430408b81d18aee041a08bc03b002e54642dd821108b611742d180d7094238f4031827f022e196410089f6822f11743a340639c7a045c1ed84fd00c5045e06b81170cb2074410081f688bb)) (q (ReplayFast.packedGroup 6 0x17943de80f2821b0cc419e86cb0bca2b7a07fc0d501962e5420087f10ed21f7408684b509062d5a072c34b01c9032e8e480ca81cb0d1c067c0cd15bd032e00d8b6301aa048c04487432166035405d89890192029c6c540bba852156c05b81a316cd02d68bd8b94814f01a40538b7281531c6c08e4079838e02a403c4097800a44a2049c1d302d6183c002819a81072b7456b847115bd0206a5780ca80a70334029404587ee070a002c191032a02048e2800500320114049808304860e1c39280970176145405a952f02e902ee00c816d07e615341618174812f020c0228191032a02048e283870e4a001400c8029012e05b482f4097803206340c885152a5e03fa041c093068a06440ca8081238a001400c80450106145405a8099108e05341df80190806109a041c093068a06440ca8081238a00640c68045012e20c41bb83870176020c423814d0e4613741f840978322065404091c5003201141fb830b0052001482f4093810200640498045032206548e283bb0dda109a049c093032206340e08985069a0c7c3ae4093832206340028045012607044c28019069a0ca41908325028e13fc05c80970036033c0a940938102131c0c8801f032a47140028019008a024c2c986ed0776145407283f313ba0fea040c985008a4774040416990ea1dbca6a41658e56375a0b1c3e1085e32d2013c02703fe0d9a06fc00b01bd05761ef925e82b30a9c897414982920aaa0a2c2a90191030601e80c08273007416d412d808e17e208fc5a304c5026e04d8258823b157c5ba41198232159c59941198d462cda08ac7c300221bd2089c0d900ea0ef48b6911d07e64eac939400980ea036488e814502920022081c11514a229340818a190c2a18bc00183731edd040e08a8a51022602c42b38a4b020613e455883310e32293a089c103022a02fc894803500ea0edc08988b4822f1d2c0149172822b4724081410989f204243308151022a159c02c801902ea00fc89492fe822b13e4084801f0426198403f8003100604542b381dd068248da08ace971ec63d846dd92f71eb1042627c8003100604243548567246d042600187cf046a040e2b381dc819f45ec47a407f80fe039c375800300fe039c000807d22f602c406485671106006a03fc5a90006033c081807f10d2197403a80bf20a6479c38280190ace470c246852f018613c468f8545031e0f0c2578289104501fe08180cf0b5200044b283bf00fe0eb45b18c450a5e0f4450e41038b52040a067c5a9019e040e317932b22f60b2c4be80c90271033e2d48003062e469c43486fd00ea0ed406791e70e0a02fc2b386ab091a18a429780b1237213c416385450fee3daa03cc61300f10196014800c805701d401a4011808a0a74008804900290046022829d0206042400885ef297e1a54032802b2511019600880490082023408481030fb253142d087b9042e2c34a608b0b08fa2192008c109008209142dd81030b4253ec008802b00ca04242d08045081d04260248041011a3c04020823b0496040c0208045160a041c4b184751619040e02280e081fb1d2441340fb8cea0792078c75b045e0bb475340e1852e0c12046c0fb0082011404680e121aa03c49d481070ff503c6070808d01fa20642f740e181c2011406780f0811b03840208045048a092c2dd8103053a1794046410381fa0104122824b01e216ec40c92fc81fb159c022804901c2190c07e8041008a002c122824b0b7608448688102811b0e64046410381c20efc022830481fb03ec4018231001903ee0708049002a03c607080450539038e321912881c3159c32882ba81bb176c26f40d78196000a069c3f90ace28749248d1e80ff122403f8c4708c6273a063c3e50b2e48c42d886f90f1d02de2358580814749e45c9409d86820d14006405f93ee09b2021c04305750146059898b126e26244c3826f12ed010e02183d30069010e02680510086134c53281f101ae0e2c085855480a34354a2b8028808749e4026403589f200a60eb80290ace040a014c0290b82075c04e80a3016e017c86e831b0b86484400c8567070e0a6401a80430e42097427483608087075c04e80a306960d1402191c91196217423688df00a1028e32f80d908ad02760eb82130cbe017e06c85c280a3472402185671939013e2b38a4080872ac4021804f23920cc402881770ab611dc235880e80a34724198805108ee29ba028c71908ee29b2027c0430052013c05f846b0161013e14b8028808700a4021855b052e02fc21f40438086156c01481d7020602dc0e185c101b2437432f831b2422013c00c8283053200d460980c2809f30042388bfc8087156c0eb836902be013c1a281030146017c0fd8042809f2ac48e4801f02be0da40e481070146010c09181810ee21fbc0278c3f08e2308a027c163239d010e2ad80508053013c0eb80430ace464c014404380860272055c2f51a2502761438152811f4fd42df845280871bf44924039808600e42b385cc8087159c0ba80398156023c72383eb00ea0fbc1e98043200e3b247ff80390b5e02743318f68813b084c8a594da811f023c05583a907d601d41f7809d0086006426384bd018e034c376816d174218e40988491082e438c3be82132665034e05583eb011e027403a83ef168a04b410992ff2665031e226871d02223032055c0ab018e) (ReplayFast.packedGroup 6 0x435f81db065e011c401834b009a05a2023c80300021d24888898507120a72012d52b26f9008e2b3807507a6019c35f80010b46011c492805f115601b40118081008600943248eeb1f7e0bbc804408193ba3e4c74f85b31a963bf43088aa70eda1eda036c0470002249403387970d26009400d404780ea0064033800101c232a40438243047e01b402387cf018a00941f4915b23ce51f4958871f06d901b603a80870bba08fc1218213000232a4070829904d60f4c00c86bf0b460fcc0408025017a1a4404784a10a1e000c0368182811f0684872408180ea021c2ee82430426019c2d1808f000232a4070829900320204178825d23364bfc9a4869281030f4c13584a10a1e000400c86590cae196c33b938b0d2603dc3e184c50102023419b84fb0799023e03386bf0b4617c40448692810f0004654807501c2006403386bf0b4622ac2f485b7010e011c1a68527004a0e22043c01f0d7e01d42d1849a80eb1afc2d185e7070a01d42dc80190afa11145d0407580ea00a482f40758d7e1a0400c85a30bce16d41c2811f250101ce135850e80cf168c35f917b26fa019c342806d898a1a4a033c6bf22f61a142d186bf00ea17a48bd86830cb208fc12181d300e6021c0cf8991050a132c1f4806700d9021e0e985a30d7e01d42f4823f04864a0403981770002131c097800501c63aac83893bb033a04dc05a83c1081901d60e980730d7e17742dd8359069a034c8e2934924fe081c002899080e71afc2d185e722f60e12036c019008e059a030c93b280211f435b402d805a3812012d1c90edd00262b3898514c6023c030807500e602245318009156e048c0128e3d13f20cd45908bf1212204143588637054a022455b8a630246009471e89f916420cd45f89091020a03441be869918f604fc3cc879b0ed206bc0af8161182231fc09c806d0bca1b14976928b2a56151a036cc7b027e01b46144075930a0224030856714c6002403a8ab70246009471e89f91642021c23d8c28804b048c1a58025164102462828b9680eb0184039c47d001101864c2807313be022438a80611c8d01ce03986dd130a254c3a480890e2a391c1b88981085646c44b48105006627e403a8347134e26ac7064073930a26cc4a980890e2a495a032c123157901861ba8952804b00cc035858c8013159c3ef806500120184012805e80c30054030402581760192004c0c30ea6019400c800d004a31f40048090804b296c55c81c500e604fc0128c8524f20d1c06784db17e6055491482a2804b296c09f8ab9004a320429084db07350026004811280cb0194061ca5b13f20d0406792791909021e2f2834b09c500062b38001010e102c0724001810e039406181450b520004595801a81cb021c1df402f8dd200ba05fc375290d023e20282371225021e00a802880eb022438a8e3c80c302fc14e402580c2023c60c8025010e272403a91c90ca5021e08180e70396021ca7e8bee810f01840128103068a2f841a58c5101ca023c60c80a70162021c36385670e8a31342a1873d0a310186012952b225243540588c4d189e018423e89c881cb03942b38bee81cb2db40478c1901770054492408f811e0f4c05d8117139102ee23d8c4e811f313c23b8c4c804b159c5f78025012101762f78d4e80a3082402e808e808702cc0268043017603541a2943f08fa0142065c2c111cd029e00a8000807f159c2ac8175077e0fb4065803f014e4a7c39640cb8032000406594d6807f15640ba83bf07da006400f80770bc6177401f81df00020074926829906be0e3413440a78ab205d41df83ed249a20542208003253e040c00f85e5048648dc1a08e97014e3bd204ac0950655034e0e98143000a44c2067c567078a32ac8e48b39141e033c53f8ab128e60462067c4f9239200a400a8293009a0a847c940cb8ae6160c2ff8220818700540f540b784261202053cf591eae276c37340a38c8e02cc05d401589f24724317807501460fdc03a80a7058647242de91c308324fd400a852f018601d405180d2814f472441e40a389f2028c35f91c90f99028e27c8075058647242a0405f8146262402f83311b71028e02f8a2101460d045c940a38a72017e02f80b502ee1d4c4c480a7019202ec6e1405f971a02d45b9852100be2e24510813f02460e6c00d8493014600960eb8024816b035405a80d501962e4c3a480b7066220ca05bc0cf144203540658b93016e2e0c093805f171245c45c686710e9253c44d4800d13122e2c1a581cb0da2121456f806b09d902de06a80cb17264a145c680b716ce03ac072800c81d7032c5c9874914420cd4086869916ad033e0658b9301aa2dcc292851f17064a145c640cb81aa032c5c6847f01aa2e2c0658b8d0a7a2e543a5873500be2e24510868d0e62206c3f2819921b1032e05a873d1442017c5c48b73072a1fc440b873080f707348bf90f105a1017e51085670036159c5c680cb00be006403a80cf21de03ac06c952703c201ec0a440eb8ace124a067c05f0ace052c2498abf077a217ca1840cb816e2d9a02fc0cb172a035407f811d019e0d1c5c9866d030a2e2c9fd868500bd033e08e8b5701d6033c5c940eb81fe032c5ca80d5225a06145c180eb1715033e1a580ce823b435407fcb8d01fe2e0c06a80cb172a048ca3980b717262d9c34b8749191a043407286cb1c7a))) (q (q (ReplayFast.packedGroup 6 0x22470e842b006500863398679023a04e4010411d8dfe087208dc67b267d046616780f8805f1284017409382c6024a08bc04f053904360028e8681eb00140b040ef809e445a071c04f2189037ea7483a6818f089c0634093888e024a069c0b3051901ee0968144806f00dc7eb404f80f600560b8804f0029014e654805281230b9c208808d01be079a028c03300a2039415f8567057a03bc069801f033228740a4809106620d3418e80f501c61c641b4814d122e043207ac09101a6039450e8033069a0c7400f819900a20af415f917b12b605ac1b5810c81cb159c0a540d38ace00cc0a480d30122008c2e38001066201441a680f5019e05a4261816d02e60b0408b81bd024603949c4827927f2047207ac03301220d342b3814901a6008c2e380010662014415f82bd01de038c08f815f0e7a06f4091814d271209e49fc80f481a7013401981d30e2e02440008299121e13cc00f80a18ace27740a5409180a2024415e82c1019d024601980d30232159c89480a10121034e02882bf0066052408f8343001902860b4811728e605b2048d52b01c9014603a856700a2212c07c40518066052403a811b059228ac0358091173e119c42c8bbd00a20282048c01f023601d41648a2b00d635a4019814906861cf4069814d22f654ac247800102460da40ab80911749034e00f811b00ea0b24515806b1ad200cc0a48343039e51cc336836b091e2e94894907b01a641b4282831d0aba02844ba411b84a6036203ac56715da046c23e80ce801319ec0044033808e200c000803300e9022e6b6808a83370b841718017265106666b48239200d0656088806c832708cc85d91bb01010306064803180020602016c031018200b20c8c2ef1c55063e16e841a805300a498740438052010a0c6c02909ed0186014806081fb00a41cf4019803203f20c5c029279900260148008804f006401340dd803203720c3c0290f150616014838880ab00a402a4183803220e202bc02900ad00860148020830300a439441678032059a0bec01906b905de01486a082eb00a416b401b8052006a0b9c02907ad05c601483be82db00a4145416b80520aba0b4c0290b9d058e014817282c300a4a57415f805208da0aac01909b10536014899e829700a41e2414980521eea0a3c0290e2905160148cd4828700642c4413f805252aa09cc019085104de01492fe825f00a491b40c98052032208fc029128d0476014896a823700a44b041178052252a089c029130d043601489b6821700a44bc41078052263a07fc029132503e6014899a81ef00a44dc40f58052278a077c02913d503ae014899881cf00a44a240e5805225ca071c02912b10366014899c818700a44e740b5805225f2049c02913a501160148174805714d4049402981b213e40158029016a030c3a98045038643bc1a2810b25860ab2014c029005643bc0eb80e323ce13cc4ee402989f200a401590ef0236038a06cc0d900564372071c7530056437406c8d1e81a3112c8c18246818b00ac912404580560112061c02b020d00de01b8ebc817b3a8c7388ea51d3619140b1408b87ea00d203ec35103d901ee00090d4809f0004a954015802a01f201ac035009e01ec2b387fa80f7013c01980bd069a02f403d82c9011502f603d82c9009e01341b291b1135e4354a959129137e27144a780bd049a192407740bda1aa423c82f407b809e2c341b2807b211e229203dc0b300be013c58683652362300401985ef143a30f44e0824d04ae215405e80c3187e45ec2b38a9f117230dc521834d00f60c8c30394ee818702cc02f804f161a0d948d88c0106d602cc02f804f161a0d948d88c01049a270406287b301ea030a062c3570189030e3ba80b300be013c5868365236230044e080f90186031654f94fd077d030e0af9271030e508461b40bda1aa54ac8948c37187e2a7c1b7815f06ae1ecc07a8766811702cc4bd804f068e258c1b291b1135e022c1b58369138a45ec4a7408b809e17bc0278963003e03b2027c0c3009e159c062404f8ace022c05e804f018626fc5ee8c3917fe0394068408b817a013c061945b0ef626fc5ee80c5153a04f419a808b17fd02f60619091068a435405e40c5816602f48d88b64809f013c061c0c31695022e09183690115030e05980c30ace0b32061c0c30a5647d406280e328b6261421589bf148212e45ee8bff153a142409e83350115038e06280c323ea14ac07280e3009d03968bd94fd1195038e2b389bf17ba2ffc61c80d183162a72062c55b0de6030c847824d242207c48fa852b018a03444d189af027a0cd49da82d513860c544c2842b0f4a253c4e287af06ad0346061852b23ea48440f8847d018b27045ef8c01027a0cd416a83150f521dac26a8c3d130a10ac1aa8a9e8187030c2b380bc8187156c1df40bd986e26fc1608ba8817700142c240b580460b0a04ad3e11c39023e08181230161021e34b81ac8107184c7c940818b22420c0df40759f7a033a029c01103cd011e401874922220d1c029834f008e01d48698225099e002203ac053069e1ed2036c0052185014e1a7805310060444000834b068e26142b390c300ce0334838808280cf000414e405385d2159c1a5880500a603341e240538696014a023c80303b6000435f832f00ce011c1a5804d068e1d24066907b012a1ce424340679006) (ReplayFast.packedGroup 6 0x60a041c0f501c101f670e84ab009e09ec55384b101163e2a03cc079060e06e203cc1911c8d01d650e80e480bb46c401840458206159c04d809f08e6299a018c56700ba01d45f68031011202ca018c01500ba01d45e680450062041403e8079010602cc13c873b145219a48bd8a91024a02745ce407d816200c408280f900ba01d405b8bed14520d1405981cb024e0cec5ce4031814a01145e6805d00ea28a45f680b3016e0d145ce803122262f4433680a912b600ac5d882d31796184ca0686d10a2601f2054c05d00ea00c48898bd1016e0d145ce8bed016628a41c98a908063017403a804517da02cc51480f9016e0d140548015053209740e9837f017a2e5c13c86dd098200c205ec1d31522017403a8bed016628a405b8345173a0e4c5e840b780ba01d40228a2917da02cc1a080150532096c894952b07020e0c54880b717a206c43908f55017e0d8404687c303cd02ce0598bce810702f45e84045808a020a05ec0890185020e2b380b31451011602280b30106159c5e84083808a02cc03c80c700ba01d42b38015179e01fc5a48363173a45ec14c82d515220934a0683690f62314a03cc05d00ea159c2158bd0808b159c374805d00ea01140e98083225249a403c408383a6017403a9269010501162b3805d00ea01145488bed010501e602e8075068a28ca022c0c70ace02f402280f900f22ec2022c4710089031e2b380b31745030e0418bd68173008c3ae40b3817202ca044c0b30106022423e8bd4811302cc044847d1455022602e807522f60d8c40080b3039e022409180c308fa2e7a061c73d0ab6005409e91e9073619a428287108167036423880fe8107020c07f80b30107031c041847d14560d04336805d00ea44a41a28b9f0d1e07cc5d940838106022623e8a92810711f45e9947314550176061805d0ace00840418bd508fa2f42041c089042601442b380150186020c2b38473179903262b3817080bb01740648567179d032602e80c3018f11f45e940c38112159c07c80b388e2036202ec08900ba02cc109856708e20462058c07f16910176353821300a2030c2e5805d018e030c2b38213016228a407c8343124e2f1ca568319001902c6061847d0162031c061873b0b96026c1a188592132041ca5680ea818f030c2b38bad01f211a45dd40c38ace02f606c8bcd017311cc044405d803e017205bcbd106ea2a42059c0d900d628aa058c1cf039a026a044c56717622ecc022c47d01fd002601f80b70bca00cc0278f930032011405881d5001219d432c865b05e604ec4fc86de808b02cc2f280330bbe013c044826502c21a6c35d80090cea196c30c80ef053202e40ac817505721144022408981662614027829b0bca00cc08a808901f603c205bc0b30bca00cc027826503ca0a62059c5e501e502c62f2803304690066058801907d243541c183810e4a06d422980448163008c05880f5079d02c608b80a48033076400c80af80460f3a00cc0af0b4a4a7c05894fb048a0062058c49d02e102be0b785a50b76221a00ccc21003102b61818ffc81532e745e683a51751029603f80a8813f11d404d403182aa00c420f409b823e159c07384710205026612a8298811f192c421408b89de026495d92c10c160a640c5407f84d601fc317892480ff013c045917b04d601fc01484db01663e4c30b808e80ff45ec059826b0136027c03f8153117641c204dc0b30116048443a809b22f609ac0528e971d323a6c000802302fe09d41488f9311a207dc690948126fe0c440638e70814b02cc045809b22f609ac1838f5500020324838409b85fa0c0474c408ba2f609ac045809b26e2069402788cf0159026e04580b31c7a145c6fe408b800209ac069917b000a00a4044401b8196051a002c0f5000a02240028023098e006c1e980fd0af1006e00d84bf098a131c25080db00460004045831b01ae2a9c1fc80f7092a3a7c05b809a8117008c00084c7098a128406d80050115021e00085f7143a07bc3c09081090209240578d491df2021c10d408b943a035c5538f93015e20440588645051e030c05280bc8037131c002802300360fc407e401b8046000426384c501b6022c0db84c70949001600280db0212006c00281168213043c8bd86850d7a41ea077c20f1605036e0009070813f03bc04f80db18924adc03d40db813e10dc6e192b7257a535204fc4331f1d01ee04f80db0d521b240278f93001a3a7c084812f083a01ec1818f8881b7013c7c98c490211009e06d8026819b0a7483880a98ace006a049c29d00d3159c014804f00d2010c7c980cd0152218c04940cd868e0d2c06682a0813f03d4a6a406984ca010e059801a805345ec010804f013e54ac021804f0e2200a48bd811b04f241c406a8f6906d2042c0348b588237372c6de83091b2503be0278f9281bb45ec0c64091863a066a043c91f2461011e04882e88043002402788b1008e53da004c7410cf619e4004802101de013c998870f02fa037436d81430b7200cc043851109461814a76817a81df0084077811d023619ec8bd834b025903be89080ee825b00cc26881291c39047608e8179007e4f7a08ec67b253a1d04096811d0692163c36e884d22f619ec0448021001235e40c4412d8cf6037400f411d80420024339867b079210ac019929d094644f4209402180120084093917b0cf6)) (q (ReplayFast.packedGroup 6 0x1200cc00b00060d2c3428f95164a00e4723400b80ba000c00583470429002e0008017025229742e584da800b1d1413c80e3109a0be2001c4a1014e008c01a8213005e00ac14c93230062000c00c80050846002a018c3d300e500be01780c101c100be05380350492038401183f5006200f414c804b03a600bc349403d80ba04dc8398692806b13940724023814e0eac0708185053241ec8bd898503a61c941e78167032e1f8401a8022807745ec34283ce807329743368a5f0cde019200dc29f003500de14f80e8806b0a7c4874031853e0212017c6cf006100b684880308047486c018400180023a8a010c0011c0d00760008e9e8033000476a4017800237f2009c0011a41002e0008edc800f29b40918aca800b3bac000c04f0002039400580050002001c0098035042e005c078400b8082001600080e5003a000c0038013045608b4005800501ea129c25b8133003210f4139401d803a001c005800511dd007600080e4802f16ec01b400b80a6008c005822b045a0072005c0530046001c009801705ca08cc05540018042001c00080b9000e3d0c80380050015005e00382f900462c72000c0010426005c2b38001000e00bc00288ef00860a7404b8184802f00f407a807f000e004c43a88d500f2005c016803b056e0f9401c87830902191c3a784a10326175437486a70d0900f600080070c8600f4002875c807b001c43a803b014600e201dc2ef025500e60038fad060e38ca017c0070d2500860038038803b001c009815a802f001c0098d69060e0bbc68a400b94d6001e00580070032004c013800b000e006400e802100f6005c0524021809a01448d8809100e90076000800b000e00742d587cf00410076003801d009247740338068803b002c00380190026019c026801c8017001c00c80130496002c0178195079d00be0038019002600bc1254017800e00ec00c801700e9009e11d80e4804305ec2608020803b0c34203823301c9005e9bf8017003a001c18e92ad00020a6404c835b283e08442c780dd0709002e02785ab06960d14010937d255a13045cb4007802601fc00383310002009c33480050046002c1098a1d01da43ec183843100e1002e0728007004e008c002800100fe002c009880d255a026402f809b1ed20c1c04a4027800e009c0238053007a013447b405380260c4c47294d4808f0394013c027000e002c11f83cf022200f447b808d0d0d00f6088806d0c85009e009802701da0c2428e402781ca001c000807f0016004c109880d049207fc013805301760332013c0550079001e0058013009e001c0798ca90532095401d804704c9001e020804f0016004c12281ff03fa009c83794810666001a013c2e704ca10440888053011a134c0134041802608ec12580e4807b1c2c240824e8017004c01e804100ae002c05040578082014401e8057004623da02bc041007a016c08880050a9e016402b405b80fe0104028803d002600b4a6a805b010e4dbc00b937e80b7004c495830708710166009821901c9015e0098d6b01c9010601e80010082128400580570026092401183450e15002e2508665063a15d4010822502224774005818e804317c4010820e80af044408680cc808300f40208111000201b40664041807a02bc009802d00fe084c01e8001049217dc44681ef1ada1e0c240874f00820c1c70c83ff1c9a39540ae8e5280ab004c189889d0201010603f80131ad2401c0a08ffb02ba3fd201ed129007a014401d8264807b004c1258803004a0b9c132808d095100962d180248077004c0728217047619fc01bc5a322aa00242f5403584520032009c037006a00140098039801a0bec1758fa6806b00dc01a801301ea0ba201bc0130d2500d636c8035013a0014027803707a6003417d803902c900de01f809d006a00140a88059018900d600982e9005f0004066401380fe1b6402a801300824774002804f0942131c262802f07a6003424082fb1ece3fec06b809f0146191c03b80ce805f0154009906f000a015c01a817700aa004c002906f00ae00d402091dd098a131c250804f00fe1b64017900708760bec01b40358b4601bc196402f8026013c14e8055254241bc852804123ba131c00285c7005e00d402680a301a22402017c055002601048ee84c70942013c00286d907fa037a009c05500fe004c00c804f00720c1c017809500be038495b803d1c4239b401d8e68807b004c02a802f00fe006401c8307009e025402f80e1256e1b640678333001a08f41e985951cca384c73080890c6a201c30f402f8026102402a40138666015400680230026401c1838e628027016c1998013001a013c1e9805500fe1b6403e808b0c8e024c01e82b709021e0c3a785d501021a9c01740938026016c02a83d3009e0ccc006807d1ca1022e0278e6480fb008c2fb807f0db20c1c9d087830e9e402432380cf0c6a08f4785405b80fa004e02a809d0116024c00980350046016ca124013806a015401183070026016e02d813e813f00fc803409d809e0a74049809b8ace010a049cf69060e3872045c3330019015603f86d9079e010408891dd009e128402a83d30902022c01c82fb019a03d4006408b879e022c036800d0a9202b202ac3cf0082477402a808b809e024a044c4331cc101f61e9807f0db23dd4240807d202d01de03b87c10222) (q (ReplayFast.packedGroup 4 0x5c0094001803611f400d807f001e0d145f68001000a002c0038009039645ec39d813d0d1e00449d78123003247a4334801c801f006c5f680208003006c23e801500023e4c374800e804311f403f80210009008e0358044803701fc00d402180c6001a000c0010085007600080288037000402f40198002061a00bc0010099004600080d4801f0004882400d8002044a005c001172100260008b54800f00045c740058002287a001c0b500030324000803f000200142d180070bba000c004952b0d06195c0059129002204c416f93710caa1f0c16c90d500c20032005c001000a000c004802506f1001e0018001000a54ac004916a800b00140019129022a0ba2002c005001e053c0224005801a000e04180af0003000c00091288007000c05381808007000412580270003020c00091290002000c002801f000e1d2466f9121006d001e000800d008a0d04053801d1f7a001c01040058002000c173805d003e00b49568378800700041258001026a0392000c0010006261401d4001814e000c00280010016136c010400b80360252000c003014e005c000808f09b5001602e8005068a002c956869280170014070834500ba1ed409b82e0800b0014001803301ca007c1a68a1d08620c7452e84db0b963d0a002c05d014e002c1a280190416) (ReplayFast.packedGroup 0 0x159c00d807f0002003423880028003000400f80e50046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29151 : (runProg 6 (evenMask 217) (s29151,get4 s29151 0) p29151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h40 h44 h76 h82 h88 h90 h94 h96 h102 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R (R (R Z7707 u44 44) u94 94) u108 108),(R u1 Z3 1)⟩,⟨Z950,(R Z4919 u76 76),Z950,Z950⟩,⟨Z1885,(R Z5669 u120 120),Z1885,Z1885⟩,⟨(R u113 Z2733 113),(R Z7041 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4174,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1088,Z5071,Z1088,Z1088⟩,⟨(R u40 Z2053 40),(R Z5847 u120 120),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3012,(R Z7185 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R Z401 u104 104),(R Z4608 u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1302 26),Z5254,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2345,(R Z6714 u82 82),Z2345,Z2345⟩,⟨Z3211,(R Z7317 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z692,Z4792,Z692,Z692⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z5399,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2533 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,(R Z7535 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R (R Z7762 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z977,(R (R Z4949 u76 76) u120 120),Z977,Z977⟩,⟨Z1929,(R Z5759 u102 102),Z1929,Z1929⟩,⟨Z2778,(R Z7092 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),Z4276,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1130,(R Z5157 u102 102),Z1130,Z1130⟩,⟨Z2136,(R Z5872 u120 120),Z2136,Z2136⟩,⟨(R u127 Z3062 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4696,Z459,Z459⟩,⟨Z1375,Z5294,Z1375,Z1375⟩,⟨Z2363,(R (R Z6750 u82 82) u88 88),Z2363,Z2363⟩,⟨(R u127 Z3248 127),(R (R Z7389 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4812,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1733,Z5441,Z1733,Z1733⟩,⟨(R u113 Z2568 113),(R Z6915 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3566,(R (R Z7573 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R (R Z7836 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1006,(R Z5017 u76 76),Z1006,Z1006⟩,⟨Z1977,Z5788,Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z7117,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z290,Z4350,Z290,Z290⟩,⟨Z1192,Z5183,Z1192,Z1192⟩,⟨Z2179,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2179,Z2179⟩,⟨Z3115,(R Z7237 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z531 15),(R Z4743 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1410 26),(R Z5318 u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2395 u102 102),Z6778,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3291 127),Z7450,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4865 u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1798,(R Z5491 u120 120),Z1798,Z1798⟩,⟨(R u113 Z2634 113),(R Z6951 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,(R (R Z7626 u44 44) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1064,(R (R Z5044 u76 76) u120 120),Z1064,Z1064⟩,⟨(R u40 Z2036 40),(R Z5812 u102 102),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2955 113),(R (R Z7163 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4512,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),Z5206,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2238 u108 108),Z6559,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),(R Z7270 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4769,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5373 u102 102),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6819,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3380,(R Z7509 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4890,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1830 40),(R Z5618 u102 102),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2688,Z6998,Z2688,Z2688⟩,⟨Z3716,Z7674,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R (R (R Z7725 u44 44) u94 94) u108 108),(R u1 Z18 1)⟩,⟨Z964,(R Z4927 u76 76),Z964,Z964⟩,⟨Z1896,(R Z5678 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2744 113),(R Z7050 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z193 u76 76),Z4190,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1092,Z5084,Z1092,Z1092⟩,⟨Z2109,Z5853,Z2109,Z2109⟩,⟨(R Z3016 u90 90),(R Z7190 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4624,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1306 26),Z5270,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2350,Z6721,Z2350,Z2350⟩,⟨Z3220,Z7340,Z3220,Z3220⟩⟩,⟨⟨Z696,(R Z4796 u120 120),Z696,Z696⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5405 u120 120),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2537 113),(R Z6884 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,(R Z7545 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R (R Z7782 u44 44) u108 108),Z35⟩,⟨Z981,(R Z4962 u76 76),Z981,Z981⟩,⟨Z1933,Z5770,Z1933,Z1933⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7096 u94 94),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z262,Z4296,Z262,Z262⟩,⟨Z1168,(R Z5161 u102 102),Z1168,Z1168⟩,⟨Z2144,Z6031,Z2144,Z2144⟩,⟨Z3086,(R Z7215 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u26 Z478 26),Z4716,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1389 u95 95),Z5299,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2367,(R Z6754 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3253 127),(R Z7399 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4834,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1752,Z5469,Z1752,Z1752⟩,⟨(R u113 Z2573 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3578,(R Z7584 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R (R Z7846 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5022 u76 76) u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2019,(R Z5794 u102 102),Z2019,Z2019⟩,⟨(R u40 Z2875 40),(R Z7124 u94 94),(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨(R Z297 u102 102),Z4366,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1201,Z5189,Z1201,Z1201⟩,⟨(R Z2183 u108 108),Z6255,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3121 u108 108),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4749 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1429,Z5323,Z1429,Z1429⟩,⟨Z2401,(R Z6796 u88 88),Z2401,Z2401⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7486,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4869 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,(R Z5496 u120 120),Z1809,Z1809⟩,⟨Z2664,(R Z6957 u88 88),Z2664,Z2664⟩,⟨Z3661,(R Z7639 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,(R Z4106 u76 76),Z141,Z141⟩,⟨Z1075,(R Z5052 u76 76),Z1075,Z1075⟩,⟨(R u40 Z2040 40),(R Z5816 u102 102),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2965,Z7167,Z2965,Z2965⟩⟩,⟨⟨Z356,Z4564,Z356,Z356⟩,⟨(R u26 Z1289 26),(R Z5213 u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2305,(R (R Z6611 u44 44) u108 108),Z2305,Z2305⟩,⟨Z3177,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),Z4777,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1506 26),Z5380,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2509 49),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u26 Z875 26),Z4897,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1847,(R Z5623 u102 102),Z1847,Z1847⟩,⟨(R Z2695 u120 120),Z7014,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3733,(R (R Z7680 u44 44) u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R (R Z7743 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z969,(R Z4935 u76 76),Z969,Z969⟩,⟨(R Z1918 u102 102),Z5689,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2765,Z7058,Z2765,Z2765⟩⟩,⟨⟨(R u1 Z213 1),Z4230,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1096,Z5098,Z1096,Z1096⟩,⟨Z2115,(R Z5860 u120 120),Z2115,Z2115⟩,⟨(R u63 Z3037 63),(R Z7200 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4648,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z5277 u102 102),Z1341,Z1341⟩,⟨Z2355,Z6732,Z2355,Z2355⟩,⟨(R Z3228 u94 94),Z7354,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z708,Z4803,Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5414,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6902 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R (R Z7790 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z985,(R Z4987 u76 76),Z985,Z985⟩,⟨(R u40 Z1937 40),Z5775,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2804 u102 102),Z7104,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z272,(R Z4304 u120 120),Z272,Z272⟩,⟨(R (R Z1179 u88 88) u95 95),Z5168,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2154,Z6091,Z2154,Z2154⟩,⟨(R Z3096 u44 44),(R Z7224 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4726 u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,(R Z5307 u120 120),Z1394,Z1394⟩,⟨Z2378,(R Z6762 u82 82),Z2378,Z2378⟩,⟨(R u127 Z3260 127),(R Z7409 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4840 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1761 u102 102),(R Z5477 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2598 49),Z6934,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3593,(R (R Z7592 u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4038 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1046,(R (R Z5028 u76 76) u102 102),Z1046,Z1046⟩,⟨(R Z2027 u104 104),(R Z5800 u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,(R (R Z7132 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),(R Z4458 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1208 u32 32),Z5193,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2188 u108 108),(R Z6395 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z7247 u82 82) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z586,(R Z4759 u102 102),Z586,Z586⟩,⟨Z1452,(R Z5343 u102 102),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6805 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,(R Z7498 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z786 79),(R Z4874 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,Z5505,Z1817,Z1817⟩,⟨Z2670,Z6974,Z2670,Z2670⟩,⟨Z3689,Z7646,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z165,(R Z4116 u76 76),Z165,Z165⟩,⟨Z1079,(R Z5056 u76 76),Z1079,Z1079⟩,⟨(R u40 Z2044 40),Z5828,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u26 Z2984 26),(R (R Z7174 u82 82) u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u40 Z366 40),Z4574,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u26 Z1294 26),Z5220,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2327,(R (R Z6655 u44 44) u108 108),Z2327,Z2327⟩,⟨Z3197,(R Z7290 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z658 79),Z4782,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1517 26),(R Z5386 u102 102),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2525 113),Z6845,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,(R (R Z7521 u88 88) u94 94),Z3452,Z3452⟩⟩,⟨⟨Z917,(R Z4901 u120 120),Z917,Z917⟩,⟨(R (R Z1865 u104 104) u108 108),Z5634,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2699 u120 120),(R (R Z7030 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3760,Z7686,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R (R Z7754 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z973,(R (R Z4943 u76 76) u102 102),Z973,Z973⟩,⟨(R u40 Z1925 40),(R Z5754 u102 102),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2773,(R Z7085 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z227 65),Z4254,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z5134,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2130,Z5865,Z2130,Z2130⟩,⟨(R u127 Z3051 127),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4672,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R Z5284 u102 102),Z1364,Z1364⟩,⟨Z2359,Z6738,Z2359,Z2359⟩,⟨(R u63 Z3237 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z719,Z4807,Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5434 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6907 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3539,(R Z7562 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R (R Z7811 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z989,(R Z4998 u76 76),Z989,Z989⟩,⟨Z1941,Z5784,Z1941,Z1941⟩,⟨(R u127 Z2846 127),Z7108,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z281,Z4322,Z281,Z281⟩,⟨Z1185,(R Z5175 u120 120),Z1185,Z1185⟩,⟨Z2168,(R (R Z6151 u44 44) u108 108),Z2168,Z2168⟩,⟨Z3106,(R Z7228 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R Z510 u90 90),(R Z4736 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1402,(R Z5311 u120 120),Z1402,Z1402⟩,⟨Z2386,Z6771,Z2386,Z2386⟩,⟨(R u63 Z3267 63),(R (R (R Z7439 u44 44) u94 94) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4859 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,Z5481,Z1788,Z1788⟩,⟨(R u113 Z2623 113),Z6944,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3632,(R (R Z7618 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1053,(R Z5038 u76 76),Z1053,Z1053⟩,⟨(R u40 Z2032 40),(R Z5807 u102 102),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u113 Z2946 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4502 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1239 26),Z5200,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2230,Z6535,Z2230,Z2230⟩,⟨(R u127 Z3152 127),(R Z7255 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4765 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1490,(R Z5354 u102 102),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6815,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,(R Z7503 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z793 79),Z4881,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1822,(R Z5589 u102 102),Z1822,Z1822⟩,⟨Z2681,(R Z6990 u94 94),Z2681,Z2681⟩,⟨Z3701,Z7651,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z179,Z4142,Z179,Z179⟩,⟨Z1083,Z5066,Z1083,Z1083⟩,⟨(R u40 Z2048 40),(R Z5835 u120 120),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3002,(R Z7178 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u40 Z373 40),(R Z4596 u102 102),(R u40 Z373 40),(R u40 Z373 40)⟩,⟨(R u26 Z1298 26),Z5243,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2339,(R (R Z6687 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3201,(R Z7310 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z688,Z4787,Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5390,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6853,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,(R Z7528 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z940,(R Z4906 u76 76),Z940,Z940⟩,⟨(R (R Z1870 u104 104) u108 108),Z5648,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u49 Z2719 49),(R Z7037 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3773,(R (R (R Z7692 u44 44) u94 94) u108 108),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R (R (R Z7718 u44 44) u94 94) u108 108),(R u1 Z4 1)⟩,⟨Z960,(R Z4921 u76 76),Z960,Z960⟩,⟨Z1892,(R Z5675 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2738 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z189 u76 76),Z4176,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1089,Z5072,Z1089,Z1089⟩,⟨Z2083,Z5849,Z2083,Z2083⟩,⟨(R Z3013 u90 90),(R Z7186 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4610 u102 102) u120 120),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1303 26),(R Z5255 u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2347,Z6718,Z2347,Z2347⟩,⟨Z3214,(R Z7321 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z693,Z4793,Z693,Z693⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R Z5400 u120 120),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2534 113),Z6881,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,Z7763,(R u65 Z31 65)⟩,⟨Z978,(R Z4950 u76 76),Z978,Z978⟩,⟨Z1930,(R Z5760 u102 102),Z1930,Z1930⟩,⟨Z2779,(R Z7093 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z247,(R Z4278 u102 102),Z247,Z247⟩,⟨Z1135,(R Z5158 u102 102),Z1135,Z1135⟩,⟨Z2141,Z5991,Z2141,Z2141⟩,⟨(R u127 Z3063 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4698 u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1376,(R Z5295 u120 120),Z1376,Z1376⟩,⟨Z2364,(R Z6751 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3249 127),(R (R Z7390 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4828,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1735,Z5450,Z1735,Z1735⟩,⟨(R u113 Z2569 113),(R Z6916 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3572,Z7577,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R (R Z7843 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1016,(R (R Z5018 u76 76) u120 120),Z1016,Z1016⟩,⟨(R u40 Z1978 40),(R Z5789 u102 102),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2855 u120 120),(R Z7118 u94 94),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z294,Z4354,Z294,Z294⟩,⟨Z1194,Z5186,Z1194,Z1194⟩,⟨Z2180,(R Z6223 u82 82),Z2180,Z2180⟩,⟨(R Z3118 u108 108),(R (R Z7238 u82 82) u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4744 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1414,Z5319,Z1414,Z1414⟩,⟨(R Z2396 u102 102),(R Z6793 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3293 127),(R (R Z7479 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z758,Z4866,Z758,Z758⟩,⟨Z1799,Z5492,Z1799,Z1799⟩,⟨(R u113 Z2635 113),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,Z7629,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4076 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1070,(R Z5047 u76 76),Z1070,Z1070⟩,⟨(R u40 Z2037 40),(R Z5813 u102 102),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2956 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4554 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),Z5207,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2240 u108 108),Z6563,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),(R Z7271 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4774,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5374,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2503 u108 108),(R (R Z6824 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3420,(R Z7510 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4891 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1831 40),(R Z5620 u102 102),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2689,Z6999,Z2689,Z2689⟩,⟨Z3719,Z7677,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R (R (R Z7726 u44 44) u94 94) u108 108),(R u65 Z19 65)⟩,⟨Z965,(R (R Z4928 u76 76) u102 102),Z965,Z965⟩,⟨Z1897,(R Z5679 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2745 113),(R Z7052 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z4194,Z194,Z194⟩,⟨Z1093,(R Z5085 u120 120),Z1093,Z1093⟩,⟨Z2110,(R Z5857 u120 120),Z2110,Z2110⟩,⟨(R Z3017 u90 90),(R (R Z7191 u82 82) u94 94),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4634,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1307 26),Z5273,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2351,Z6729,Z2351,Z2351⟩,⟨(R Z3225 u94 94),(R (R (R Z7348 u44 44) u94 94) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z697,Z4797,Z697,Z697⟩,⟨Z1659,(R Z5409 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2538 113),(R Z6887 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R (R Z7787 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z982,(R (R Z4963 u76 76) u120 120),Z982,Z982⟩,⟨Z1934,(R Z5771 u120 120),Z1934,Z1934⟩,⟨(R Z2801 u120 120),Z7097,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z263,Z4298,Z263,Z263⟩,⟨Z1174,(R (R Z5162 u102 102) u120 120),Z1174,Z1174⟩,⟨Z2145,(R Z6035 u82 82),Z2145,Z2145⟩,⟨Z3093,(R (R Z7216 u82 82) u94 94),Z3093,Z3093⟩⟩,⟨⟨Z481,Z4718,Z481,Z481⟩,⟨(R Z1390 u95 95),(R Z5300 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2368,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2368,Z2368⟩,⟨(R u127 Z3254 127),(R (R Z7400 u88 88) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4835 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1753,(R Z5470 u120 120),Z1753,Z1753⟩,⟨(R u113 Z2575 113),Z6929,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3579,(R Z7585 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4032,(R (R Z7847 u44 44) u108 108),(R Z87 u82 82)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5025 u76 76) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2022,(R Z5797 u102 102),Z2022,Z2022⟩,⟨(R u40 Z2878 40),(R Z7127 u94 94),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R Z298 u102 102),Z4450,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1203 u32 32),(R Z5190 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2184 u108 108),Z6311,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3122 u108 108),(R (R Z7244 u82 82) u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4751,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1438 96),(R Z5324 u120 120),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7489 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4871 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1812,Z5499,Z1812,Z1812⟩,⟨Z2665,(R Z6958 u88 88),Z2665,Z2665⟩,⟨Z3663,(R Z7641 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z158,(R Z4108 u76 76),Z158,Z158⟩,⟨Z1076,(R Z5053 u76 76),Z1076,Z1076⟩,⟨(R u40 Z2041 40),Z5819,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2977,Z7169,Z2977,Z2977⟩⟩,⟨⟨Z359,Z4568,Z359,Z359⟩,⟨(R u26 Z1290 26),Z5216,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2312,Z6615,Z2312,Z2312⟩,⟨Z3194,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),Z4778,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1507 26),(R Z5382 u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2510 49),(R Z6836 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3437,(R (R Z7518 u88 88) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u26 Z878 26),(R Z4898 u120 120),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1848,(R Z5624 u102 102),Z1848,Z1848⟩,⟨(R Z2696 u120 120),(R (R Z7027 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3756,(R (R Z7681 u44 44) u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z7744,(R u65 Z23 65)⟩,⟨Z970,(R Z4936 u76 76),Z970,Z970⟩,⟨(R Z1919 u102 102),(R Z5702 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2767,(R (R Z7063 u44 44) u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z221 65),Z4238,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1101,(R Z5099 u120 120),Z1101,Z1101⟩,⟨Z2116,(R Z5861 u120 120),Z2116,Z2116⟩,⟨(R u127 Z3045 127),(R Z7201 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4656,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R Z5281 u102 102),Z1343,Z1343⟩,⟨Z2356,(R Z6734 u88 88),Z2356,Z2356⟩,⟨(R Z3229 u94 94),(R (R Z7357 u44 44) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z712,(R Z4804 u102 102),Z712,Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5415 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z6903 u82 82) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3519,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,Z7794,(R u1 Z40 1)⟩,⟨Z986,(R (R Z4988 u76 76) u120 120),Z986,Z986⟩,⟨(R u40 Z1938 40),Z5779,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7105,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z273,Z4306,Z273,Z273⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5169 u120 120),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2156,Z6095,Z2156,Z2156⟩,⟨(R Z3097 u44 44),(R Z7225 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4733 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 Z1396 26),Z5308,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2380,(R Z6763 u82 82),Z2380,Z2380⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7412 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4842,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1762,(R (R Z5478 u102 102) u120 120),Z1762,Z1762⟩,⟨(R u49 Z2610 49),(R Z6935 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,(R (R Z7600 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4040 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,(R Z5032 u76 76),Z1048,Z1048⟩,⟨(R Z2028 u104 104),(R Z5801 u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),Z7134,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4466,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,Z5195,Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R (R Z6431 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),(R Z7249 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4761,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1468,Z5345,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6807 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3326,(R Z7500 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4875 u102 102),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1818,(R Z5506 u120 120),Z1818,Z1818⟩,⟨Z2671,(R (R Z6977 u44 44) u108 108),Z2671,Z2671⟩,⟨Z3690,(R (R Z7647 u44 44) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z173,Z4126,Z173,Z173⟩,⟨Z1080,Z5057,Z1080,Z1080⟩,⟨(R u40 Z2045 40),(R Z5832 u120 120),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2992,(R Z7175 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u40 Z368 40),(R Z4580 u120 120),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u26 Z1295 26),Z5221,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2329,(R (R Z6675 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3198,(R Z7291 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z659 79),Z4783,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1518 26),(R (R Z5387 u102 102) u120 120),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2526 113),Z6846,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,(R Z7523 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z922,(R Z4902 u120 120),Z922,Z922⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5635 u120 120),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2700,Z7031,Z2700,Z2700⟩,⟨Z3763,Z7687,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R (R Z7759 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z974,(R Z4944 u76 76),Z974,Z974⟩,⟨(R u40 Z1926 40),(R Z5756 u102 102),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2775,(R Z7086 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z232 65),Z4262,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5148 u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2133,(R Z5869 u120 120),Z2133,Z2133⟩,⟨(R u127 Z3056 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4678,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,Z5285,Z1366,Z1366⟩,⟨Z2360,Z6745,Z2360,Z2360⟩,⟨(R u63 Z3239 63),Z7374,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4809,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6909 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,(R Z7564 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3986,Z7813,(R u1 Z44 1)⟩,⟨Z990,(R Z5000 u76 76),Z990,Z990⟩,⟨Z1942,Z5785,Z1942,Z1942⟩,⟨(R u127 Z2847 127),Z7112,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z4332,Z284,Z284⟩,⟨Z1186,Z5176,Z1186,Z1186⟩,⟨Z2170,Z6159,Z2170,Z2170⟩,⟨Z3108,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4738 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1404,Z5312,Z1404,Z1404⟩,⟨Z2387,(R (R Z6774 u44 44) u108 108),Z2387,Z2387⟩,⟨(R u63 Z3269 63),(R Z7442 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4860,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,Z5484,Z1789,Z1789⟩,⟨(R u113 Z2624 113),(R Z6947 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3633,(R (R Z7623 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4054 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1057,(R (R Z5039 u76 76) u120 120),Z1057,Z1057⟩,⟨(R u40 Z2033 40),(R (R Z5808 u102 102) u120 120),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2947 113),Z7144,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4506,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1273,Z5202,Z1273,Z1273⟩,⟨Z2235,Z6539,Z2235,Z2235⟩,⟨(R u127 Z3153 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4766,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1491,Z5356,Z1491,Z1491⟩,⟨Z2454,Z6816,Z2454,Z2454⟩,⟨Z3372,(R Z7504 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4886 u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u40 Z1824 40),(R Z5608 u102 102),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2682,Z6993,Z2682,Z2682⟩,⟨Z3707,(R (R Z7655 u44 44) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z180,(R Z4156 u102 102),Z180,Z180⟩,⟨Z1085,Z5067,Z1085,Z1085⟩,⟨(R u40 Z2049 40),Z5839,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3003,(R Z7180 u82 82),Z3003,Z3003⟩⟩,⟨⟨Z380,(R Z4600 u102 102),Z380,Z380⟩,⟨(R u26 Z1299 26),(R Z5244 u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2342,Z6695,Z2342,Z2342⟩,⟨Z3203,(R Z7312 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z689,Z4789,Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5393,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6861,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3462,(R Z7529 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z941,(R (R Z4912 u76 76) u102 102),Z941,Z941⟩,⟨Z1873,(R Z5650 u120 120),Z1873,Z1873⟩,⟨(R u113 Z2727 113),(R Z7038 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3793,(R Z7695 u94 94),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R (R (R Z7723 u44 44) u94 94) u108 108),(R u1 Z6 1)⟩,⟨Z961,(R Z4922 u76 76),Z961,Z961⟩,⟨Z1893,(R Z5676 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2739 113),(R Z7043 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4178 u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1090,(R Z5079 u102 102),Z1090,Z1090⟩,⟨Z2084,(R Z5850 u120 120),Z2084,Z2084⟩,⟨(R Z3014 u90 90),(R Z7187 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4612 u102 102) u120 120),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1304 26),(R Z5268 u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2348,Z6719,Z2348,Z2348⟩,⟨Z3215,Z7333,Z3215,Z3215⟩⟩,⟨⟨Z694,Z4794,Z694,Z694⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5401,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2535 113),Z6882,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,(R Z7542 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,Z7764,(R u65 Z32 65)⟩,⟨Z979,(R Z4953 u76 76),Z979,Z979⟩,⟨Z1931,Z5764,Z1931,Z1931⟩,⟨Z2788,(R Z7094 u88 88),Z2788,Z2788⟩⟩,⟨⟨Z258,(R Z4280 u102 102),Z258,Z258⟩,⟨Z1154,(R Z5159 u102 102),Z1154,Z1154⟩,⟨Z2142,(R (R Z6011 u44 44) u108 108),Z2142,Z2142⟩,⟨Z3068,(R (R Z7213 u82 82) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z472,(R Z4710 u120 120),Z472,Z472⟩,⟨Z1377,Z5296,Z1377,Z1377⟩,⟨Z2365,(R Z6752 u82 82),Z2365,Z2365⟩,⟨(R u127 Z3250 127),Z7395,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4829 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1736,(R Z5451 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2570 113),(R Z6918 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3574,(R Z7578 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4012,(R (R Z7844 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5019 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2015,(R Z5792 u102 102),Z2015,Z2015⟩,⟨(R u40 Z2871 40),(R Z7120 u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4358 u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1195,(R Z5187 u120 120),Z1195,Z1195⟩,⟨Z2181,(R Z6227 u82 82),Z2181,Z2181⟩,⟨Z3119,(R (R Z7239 u82 82) u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z551 79),(R Z4747 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1425 96),Z5320,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2398 u102 102),(R Z6794 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7481 u44 44) u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4867,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1800,Z5493,Z1800,Z1800⟩,⟨(R u113 Z2636 113),(R Z6955 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3644,Z7631,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4086 u76 76) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1072,(R Z5049 u76 76),Z1072,Z1072⟩,⟨(R u40 Z2038 40),(R (R Z5814 u102 102) u120 120),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2958 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,(R Z4556 u102 102),Z349,Z349⟩,⟨(R Z1285 u90 90),Z5209,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,(R (R Z6583 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4775 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1499 u95 95),Z5378,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2504 u104 104),Z6826,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3432,(R Z7511 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4894,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1834,(R Z5621 u102 102),Z1834,Z1834⟩,⟨Z2693,(R (R Z7011 u44 44) u108 108),Z2693,Z2693⟩,⟨Z3722,(R (R Z7678 u44 44) u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R Z7729 u94 94),(R u65 Z20 65)⟩,⟨Z966,(R Z4933 u76 76),Z966,Z966⟩,⟨Z1911,Z5683,Z1911,Z1911⟩,⟨Z2750,(R Z7054 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z4202,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1094,(R Z5093 u102 102),Z1094,Z1094⟩,⟨Z2112,Z5858,Z2112,Z2112⟩,⟨(R u63 Z3024 63),(R Z7192 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4636,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1308 26),(R Z5274 u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2352,Z6730,Z2352,Z2352⟩,⟨(R Z3226 u94 94),(R Z7350 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z702,Z4798,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5412 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3500,(R Z7556 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R (R Z7788 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z983,(R Z4964 u76 76),Z983,Z983⟩,⟨(R u40 Z1935 40),Z5772,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7098,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z270,Z4300,Z270,Z270⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5163 u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2146,Z6063,Z2146,Z2146⟩,⟨(R Z3094 u44 44),(R (R (R Z7222 u44 44) u82 82) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z492,Z4720,Z492,Z492⟩,⟨(R Z1392 u95 95),Z5302,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2375,(R Z6760 u82 82),Z2375,Z2375⟩,⟨(R u127 Z3255 127),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4836,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1759 u102 102),(R Z5473 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2593 u82 82),Z6930,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3589,(R Z7586 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z4034,(R (R Z7848 u44 44) u108 108),Z88⟩,⟨Z1023,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1023,Z1023⟩,⟨(R Z2024 u104 104),(R Z5798 u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u40 Z2879 40),Z7128,(R u40 Z2879 40),(R u40 Z2879 40)⟩⟩,⟨⟨(R Z299 u102 102),Z4454,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1204 u32 32),(R Z5191 u120 120),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2185 u108 108),(R (R Z6331 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3123 u108 108),(R (R Z7245 u82 82) u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z562 u76 76),Z4752,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5325,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6802 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R (R Z7490 u88 88) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z765 15),(R Z4872 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1814,(R Z5503 u120 120),Z1814,Z1814⟩,⟨Z2666,Z6972,Z2666,Z2666⟩,⟨Z3665,(R Z7642 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4110 u76 76) u120 120),Z159,Z159⟩,⟨Z1077,(R (R Z5054 u76 76) u120 120),Z1077,Z1077⟩,⟨(R u40 Z2042 40),(R Z5820 u120 120),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u26 Z2978 26),Z7170,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u40 Z363 40),Z4570,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R u26 Z1292 26),Z5218,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2318,Z6619,Z2318,Z2318⟩,⟨Z3195,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),Z4780,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1508,(R Z5383 u102 102),Z1508,Z1508⟩,⟨(R u49 Z2514 49),Z6839,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3439,(R (R Z7519 u88 88) u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u26 Z879 26),Z4899,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1854,Z5628,Z1854,Z1854⟩,⟨Z2697,(R (R Z7028 u44 44) u108 108),Z2697,Z2697⟩,⟨Z3758,Z7683,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,Z7745,(R u65 Z24 65)⟩,⟨Z971,(R Z4937 u76 76),Z971,Z971⟩,⟨(R Z1920 u102 102),Z5704,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2768,(R Z7083 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),(R Z4242 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1112,(R Z5118 u102 102),Z1112,Z1112⟩,⟨Z2122,(R Z5863 u120 120),Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4658,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,(R (R Z5282 u102 102) u120 120),Z1362,Z1362⟩,⟨Z2357,Z6735,Z2357,Z2357⟩,⟨(R u63 Z3233 63),Z7359,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z715,Z4805,Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5416 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6905 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3915,(R (R Z7808 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z987,(R Z4989 u76 76),Z987,Z987⟩,⟨(R u40 Z1939 40),(R Z5780 u120 120),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2806,Z7106,Z2806,Z2806⟩⟩,⟨⟨Z275,Z4310,Z275,Z275⟩,⟨(R Z1181 u95 95),Z5173,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2159 u44 44),Z6123,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3099,(R Z7226 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4734 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),Z5309,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2381,Z6767,Z2381,Z2381⟩,⟨(R u63 Z3265 63),(R (R Z7429 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4845,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1763 u102 102),(R Z5479 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2621 113),Z6936,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,Z7604,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4042,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1051,(R (R Z5033 u76 76) u120 120),Z1051,Z1051⟩,⟨Z2029,(R Z5803 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2940 113),Z7135,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4476,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1236 26),Z5198,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2214 u44 44),(R (R (R Z6515 u44 44) u94 94) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4763,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1470,Z5348,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6808,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,(R (R Z7501 u88 88) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z788 79),Z4879,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z1819 40),(R Z5507 u120 120),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2672,Z6980,Z2672,Z2672⟩,⟨Z3691,Z7648,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z174,Z4130,Z174,Z174⟩,⟨Z1081,Z5063,Z1081,Z1081⟩,⟨(R u40 Z2046 40),Z5833,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2994,(R Z7176 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u40 Z369 40),Z4588,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u26 Z1296 26),(R Z5238 u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2330,(R (R Z6679 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3199,(R Z7308 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z660 79),Z4784,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1519 26),(R Z5388 u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2527 113),Z6847,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z925,(R Z4904 u76 76),Z925,Z925⟩,⟨(R Z1868 u108 108),(R Z5640 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2706 49),Z7032,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3764,(R Z7688 u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R (R Z7760 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z975,(R Z4945 u76 76),Z975,Z975⟩,⟨(R u40 Z1927 40),(R Z5757 u102 102),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2776,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z237 65),Z4266,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z5153,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2134,(R Z5870 u120 120),Z2134,Z2134⟩,⟨(R u127 Z3057 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4680,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,Z5288,Z1369,Z1369⟩,⟨Z2361,Z6747,Z2361,Z2361⟩,⟨(R u63 Z3242 63),Z7375,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4810 u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1712,Z5439,Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3547,(R Z7565 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3988,Z7815,(R u1 Z45 1)⟩,⟨Z1004,(R (R Z5012 u76 76) u102 102),Z1004,Z1004⟩,⟨Z1943,(R Z5786 u120 120),Z1943,Z1943⟩,⟨(R u127 Z2849 127),(R (R Z7113 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z285,(R Z4334 u102 102),Z285,Z285⟩,⟨Z1188,Z5177,Z1188,Z1188⟩,⟨Z2171,Z6163,Z2171,Z2171⟩,⟨Z3110,(R Z7235 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z518 15),(R Z4741 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1408 26),Z5314,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2390,Z6775,Z2390,Z2390⟩,⟨(R u63 Z3270 63),Z7445,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4863,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,(R Z5485 u120 120),Z1796,Z1796⟩,⟨(R u113 Z2632 113),(R (R Z6948 u88 88) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3635,(R (R Z7624 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4058 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1058,(R Z5040 u76 76),Z1058,Z1058⟩,⟨(R u40 Z2034 40),(R Z5810 u102 102),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2952 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4508,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,Z5204,Z1274,Z1274⟩,⟨(R Z2236 u108 108),(R (R Z6551 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3154 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,Z4767,Z618,Z618⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5360 u120 120),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R Z2477 u44 44),Z6817,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3375,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4887,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1825 40),Z5613,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2683,(R (R Z6996 u44 44) u108 108),Z2683,Z2683⟩,⟨Z3710,(R (R Z7662 u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z183,Z4160,Z183,Z183⟩,⟨Z1086,Z5069,Z1086,Z1086⟩,⟨(R u40 Z2050 40),(R Z5840 u120 120),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3005,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z390,(R Z4604 u102 102),Z390,Z390⟩,⟨(R u26 Z1300 26),Z5245,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2343,Z6703,Z2343,Z2343⟩,⟨Z3208,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z690,(R Z4790 u102 102),Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5394 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z6875 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,(R Z7530 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z948,(R Z4917 u76 76),Z948,Z948⟩,⟨Z1879,(R Z5663 u102 102),Z1879,Z1879⟩,⟨(R u113 Z2731 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3794,(R Z7696 u94 94),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3811,(R (R (R Z7724 u44 44) u94 94) u108 108),(R u1 Z8 1)⟩,⟨Z963,(R Z4924 u76 76),Z963,Z963⟩,⟨Z1894,(R (R Z5677 u102 102) u120 120),Z1894,Z1894⟩,⟨(R u113 Z2743 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z192 u76 76),Z4182,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1091,Z5081,Z1091,Z1091⟩,⟨Z2095,(R Z5851 u120 120),Z2095,Z2095⟩,⟨(R Z3015 u90 90),(R (R Z7188 u82 82) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4620 u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1305 26),Z5269,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2349,(R Z6720 u94 94),Z2349,Z2349⟩,⟨Z3217,(R (R Z7338 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨Z695,Z4795,Z695,Z695⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5402,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2536 113),Z6883,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,(R Z7544 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z7766,(R u65 Z34 65)⟩,⟨Z980,(R (R Z4957 u76 76) u102 102),Z980,Z980⟩,⟨Z1932,(R Z5765 u120 120),Z1932,Z1932⟩,⟨Z2797,Z7095,Z2797,Z2797⟩⟩,⟨⟨Z261,Z4290,Z261,Z261⟩,⟨Z1167,(R Z5160 u102 102),Z1167,Z1167⟩,⟨Z2143,Z6019,Z2143,Z2143⟩,⟨Z3071,(R (R Z7214 u82 82) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u26 Z475 26),(R Z4712 u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1388 u95 95),Z5297,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2366,(R (R Z6753 u82 82) u94 94),Z2366,Z2366⟩,⟨(R u127 Z3251 127),Z7396,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4831,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1737,Z5466,Z1737,Z1737⟩,⟨(R u113 Z2572 113),Z6922,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3575,(R (R (R Z7583 u44 44) u94 94) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4014 u102 102),(R (R Z7845 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5021 u76 76) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2016,(R (R Z5793 u102 102) u120 120),Z2016,Z2016⟩,⟨Z2872,(R (R (R Z7123 u44 44) u94 94) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R Z296 u102 102),Z4362,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1198,Z5188,Z1198,Z1198⟩,⟨Z2182,Z6247,Z2182,Z2182⟩,⟨(R Z3120 u108 108),(R (R Z7240 u82 82) u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4748 u76 76) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1427 96),Z5321,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2400 u102 102),(R (R Z6795 u88 88) u94 94),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3296 127),(R (R Z7482 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4868 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,Z5495,Z1808,Z1808⟩,⟨Z2647,(R Z6956 u88 88),Z2647,Z2647⟩,⟨Z3651,(R (R (R Z7638 u44 44) u94 94) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4088 u76 76) u102 102),Z139,Z139⟩,⟨Z1074,(R (R Z5051 u76 76) u120 120),Z1074,Z1074⟩,⟨(R u40 Z2039 40),(R (R Z5815 u102 102) u120 120),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2961,(R (R Z7166 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z353,Z4560,Z353,Z353⟩,⟨(R Z1286 u90 90),Z5212,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2300,Z6591,Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4776,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1505 26),(R Z5379 u120 120),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6827,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3433,(R (R Z7512 u88 88) u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4895 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1837 40),(R (R Z5622 u102 102) u120 120),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2694 u120 120),Z7012,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3724,(R (R Z7679 u44 44) u108 108),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R (R Z7736 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z967,(R (R Z4934 u76 76) u120 120),Z967,Z967⟩,⟨Z1917,(R Z5684 u120 120),Z1917,Z1917⟩,⟨Z2753,(R Z7057 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z4216,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1095,Z5095,Z1095,Z1095⟩,⟨Z2113,Z5859,Z2113,Z2113⟩,⟨(R u63 Z3025 63),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4640 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1311 26),Z5276,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2353,(R Z6731 u82 82),Z2353,Z2353⟩,⟨(R Z3227 u94 94),(R Z7351 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z706,Z4800,Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5413,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,(R Z6901 u82 82),Z2541,Z2541⟩,⟨Z3505,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R (R Z7789 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z984,(R (R Z4982 u76 76) u102 102),Z984,Z984⟩,⟨(R u40 Z1936 40),Z5773,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7102 u44 44) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z271,(R Z4302 u120 120),Z271,Z271⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5164 u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2153,(R (R Z6083 u44 44) u108 108),Z2153,Z2153⟩,⟨(R Z3095 u44 44),(R Z7223 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z503,(R Z4722 u120 120),Z503,Z503⟩,⟨(R Z1393 u95 95),Z5303,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2377,(R Z6761 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R Z7407 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4839,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1760 u102 102),(R Z5474 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2597 49),(R Z6932 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3591,(R Z7587 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4036,Z7849,(R u1 Z91 1)⟩,⟨Z1025,(R (R Z5027 u76 76) u102 102),Z1025,Z1025⟩,⟨(R Z2025 u104 104),(R (R Z5799 u102 102) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2881,Z7129,Z2881,Z2881⟩⟩,⟨⟨Z300,Z4456,Z300,Z300⟩,⟨Z1205,Z5192,Z1205,Z1205⟩,⟨(R Z2186 u108 108),(R Z6363 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3124,(R (R Z7246 u82 82) u94 94),Z3124,Z3124⟩⟩,⟨⟨Z579,Z4758,Z579,Z579⟩,⟨Z1447,Z5342,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6803 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4873 u102 102) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1815,Z5504,Z1815,Z1815⟩,⟨Z2667,Z6973,Z2667,Z2667⟩,⟨Z3668,Z7644,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z164,(R Z4114 u76 76),Z164,Z164⟩,⟨Z1078,(R (R Z5055 u76 76) u120 120),Z1078,Z1078⟩,⟨(R u40 Z2043 40),Z5824,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u26 Z2981 26),Z7171,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z365,Z4572,Z365,Z365⟩,⟨(R u26 Z1293 26),(R Z5219 u120 120),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2326,Z6623,Z2326,Z2326⟩,⟨Z3196,(R Z7289 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z657 79),(R Z4781 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,(R Z5385 u102 102),Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R (R Z6843 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R (R Z7520 u88 88) u94 94),Z3451,Z3451⟩⟩,⟨⟨Z887,Z4900,Z887,Z887⟩,⟨Z1860,(R Z5629 u120 120),Z1860,Z1860⟩,⟨(R Z2698 u120 120),(R (R Z7029 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3759,Z7684,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,Z7746,(R u65 Z25 65)⟩,⟨Z972,(R Z4942 u76 76),Z972,Z972⟩,⟨(R Z1922 u102 102),(R Z5753 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2769,(R (R Z7084 u88 88) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z4246,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z5129 u102 102),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2125,Z5864,Z2125,Z2125⟩,⟨(R u127 Z3050 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4660,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1363,(R Z5283 u102 102),Z1363,Z1363⟩,⟨Z2358,(R Z6737 u94 94),Z2358,Z2358⟩,⟨(R u63 Z3235 63),Z7360,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4806,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5417,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3531,(R Z7561 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3978,(R (R Z7810 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z988,(R (R Z4993 u76 76) u102 102),Z988,Z988⟩,⟨(R u40 Z1940 40),(R Z5783 u120 120),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2815 63),(R Z7107 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z276,Z4318,Z276,Z276⟩,⟨Z1183,Z5174,Z1183,Z1183⟩,⟨Z2167,Z6131,Z2167,Z2167⟩,⟨Z3101,(R (R Z7227 u82 82) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4735 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),(R Z5310 u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2384,(R Z6768 u94 94),Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R Z7434 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4846 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R Z5480 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2622 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3620,(R (R Z7607 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1052,(R Z5034 u76 76),Z1052,Z1052⟩,⟨(R u40 Z2031 40),(R (R Z5804 u102 102) u120 120),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u113 Z2943 113),Z7136,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4498,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1238 26),(R Z5199 u102 102),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2229,(R Z6519 u94 94),Z2229,Z2229⟩,⟨(R u127 Z3151 127),(R Z7254 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4764,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1471,(R Z5349 u120 120),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6813 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,(R Z7502 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4880 u120 120),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1821,Z5508,Z1821,Z1821⟩,⟨Z2673,(R (R (R Z6987 u44 44) u94 94) u108 108),Z2673,Z2673⟩,⟨Z3694,Z7649,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z177,Z4138,Z177,Z177⟩,⟨Z1082,(R Z5064 u102 102),Z1082,Z1082⟩,⟨(R u40 Z2047 40),Z5834,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2997,(R (R Z7177 u82 82) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u40 Z372 40),(R Z4592 u102 102),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u26 Z1297 26),Z5241,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2338,(R (R Z6683 u44 44) u108 108),Z2338,Z2338⟩,⟨Z3200,(R (R Z7309 u88 88) u94 94),Z3200,Z3200⟩⟩,⟨⟨Z671,Z4786,Z671,Z671⟩,⟨Z1520,(R Z5389 u102 102),Z1520,Z1520⟩,⟨(R u113 Z2528 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R Z7527 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z926,(R Z4905 u76 76),Z926,Z926⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5647 u120 120),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2707 49),Z7034,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3765,(R Z7689 u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R (R Z7761 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z976,(R Z4948 u76 76),Z976,Z976⟩,⟨(R u40 Z1928 40),(R (R Z5758 u102 102) u120 120),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2777,(R Z7091 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z238 65),Z4274,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,(R Z5154 u120 120),Z1129,Z1129⟩,⟨Z2135,Z5871,Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,Z4694,Z455,Z455⟩,⟨Z1370,(R Z5289 u120 120),Z1370,Z1370⟩,⟨Z2362,(R Z6748 u82 82),Z2362,Z2362⟩,⟨(R u63 Z3247 63),(R (R Z7388 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4811,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1723,(R Z5440 u120 120),Z1723,Z1723⟩,⟨(R u49 Z2551 49),(R Z6914 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3551,(R Z7567 u94 94),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3990,(R (R Z7833 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1005,(R Z5013 u76 76),Z1005,Z1005⟩,⟨Z1944,(R Z5787 u120 120),Z1944,Z1944⟩,⟨(R u127 Z2850 127),Z7114,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z287,Z4346,Z287,Z287⟩,⟨Z1189,Z5179,Z1189,Z1189⟩,⟨Z2172,(R Z6203 u82 82),Z2172,Z2172⟩,⟨Z3112,(R Z7236 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4742 u76 76) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1409 26),Z5317,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2393,Z6776,Z2393,Z2393⟩,⟨(R u63 Z3272 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4864,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,Z5490,Z1797,Z1797⟩,⟨(R u113 Z2633 113),(R Z6949 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,(R (R Z7625 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4060 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,(R Z5041 u76 76),Z1063,Z1063⟩,⟨(R u40 Z2035 40),(R (R Z5811 u102 102) u120 120),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u113 Z2953 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4510,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,(R Z5205 u120 120),Z1280,Z1280⟩,⟨(R Z2237 u108 108),Z6555,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),(R Z7269 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4768,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5361,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6818 u94 94),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3378,(R Z7508 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4888,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1828,(R Z5614 u120 120),Z1828,Z1828⟩,⟨Z2687,Z6997,Z2687,Z2687⟩,⟨Z3715,(R (R Z7673 u44 44) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z186,Z4164,Z186,Z186⟩,⟨Z1087,(R Z5070 u120 120),Z1087,Z1087⟩,⟨(R u40 Z2051 40),Z5843,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z3008,(R Z7184 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R Z400 u88 88),(R Z4606 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1301 26),(R Z5249 u102 102),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2344,Z6713,Z2344,Z2344⟩,⟨Z3209,(R Z7316 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z691,Z4791,Z691,Z691⟩,⟨(R u96 Z1651 96),Z5398,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2532 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z949,(R (R Z4918 u76 76) u120 120),Z949,Z949⟩,⟨Z1880,Z5668,Z1880,Z1880⟩,⟨(R u113 Z2732 113),(R Z7040 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3795,(R (R (R Z7700 u44 44) u94 94) u108 108),Z3795,Z3795⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29151 ok29151)
