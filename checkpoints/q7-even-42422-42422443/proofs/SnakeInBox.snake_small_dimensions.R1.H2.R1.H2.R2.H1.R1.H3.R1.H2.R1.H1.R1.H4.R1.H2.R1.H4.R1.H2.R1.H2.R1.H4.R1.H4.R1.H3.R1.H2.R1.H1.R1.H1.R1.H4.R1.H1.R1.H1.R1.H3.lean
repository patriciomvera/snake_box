import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s29700 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 8707854105766852788298) (lf 57349)) (node (lf 11611234445) (lf 102265856147496) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644900102929465358) (lf 1004411577950584844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 7453367388276404027404) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 3228003) (lf 1140973575) (lf 1140973575)) (node (lf 66524279136309) (lf 7822320302841473335342) (lf 66524279136309) (lf 66524279136309)) (node (lf 46734814781461) (lf 882810541734133802) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 8117513229723985657876) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537361547) (lf 900827140072210486) (lf 10537361547) (lf 10537361547)) (node (lf 864795044787617948) (lf 1080963973643862070) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8191345281055680184474) (lf 1044932977064927282) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1121531563521933496) (lf 120959433146436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4362346513) (lf 116553870311440) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 1080980466318344268) (lf 1646665) (lf 1646665)) (node (lf 1908965) (lf 1044946171204460618) (lf 1908965) (lf 1908965)) (node (lf 2056439) (lf 882806687940509752) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 9003074085033454960744) (lf 4630618117)) (node (lf 1071961176664260750) (lf 1134999473396219944) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 12819005460) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823917) (lf 8117504218126684389388) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 954863182198259764) (lf 16711688377) (lf 16711688377)) (node (lf 117112149942421) (lf 14966734898) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 103365502009386) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736280084) (lf 1117002671837872200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 9298113878533520130106) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 12839352759550854397980) (lf 909830485197799484) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 16846119099) (lf 134153975529546) (lf 16846119099) (lf 16846119099))) (node (node (lf 88859811084653856798556166) (lf 7084306414808068325404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 9150539936938691559502) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 122609640079442) (lf 15638257831) (lf 15638257831)) (node (lf 8658034753) (lf 8707908139066776682552) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1646727) (lf 3293511) (lf 1646727) (lf 1646727)) (node (lf 133053390676114) (lf 1135001672419278892) (lf 133053390676114) (lf 133053390676114)) (node (lf 131955422773448) (lf 122605479329812) (lf 131955422773448) (lf 131955422773448)) (node (lf 16175194287) (lf 103364025614356) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981046450943836164) (lf 3441021) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 109956263641140) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804116164807) (lf 14094426194) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863572) (lf 114361155321906) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 121508719730837) (lf 1117009268907638868) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 8855392024062220468288) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 1004418178778546244) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 129757136912476) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57728185999399) (lf 7822284264148849655836) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416439435) (lf 119861129461846) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751456828358694338600) (lf 1099000919389798492) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 891820484265033796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7453250302387237781643) (lf 3277139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 9150539918246993887276) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605361377491) (lf 1004417077253636134) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107217) (lf 801722103438393364) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429642899) (lf 13087604776) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311917) (lf 1135023662652096564) (lf 68723839311917) (lf 68723839311917)) (node (lf 1549304248486510664) (lf 16376127604) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16577781943) (lf 134152767569976) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319063) (lf 92364077334544) (lf 1319063) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 9150539933640156676168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990887) (lf 1004418178912763974) (lf 1990887) (lf 1990887)) (node (lf 9445872513899808129212) (lf 9002947954557074407474) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 102816082665643) (lf 138548935098396) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132458688525) (lf 127556167467103) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052579048063144) (lf 9395961868) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473693) (lf 990899676335767620) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 155655) (lf 3309875) (lf 990907372917162066) (lf 155655)) (node (lf 12684992653) (lf 105564391079976) (lf 12684992653) (lf 12684992653)) (node (lf 131405666967751) (lf 945832893937762316) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930667) (lf 8117450174931155845132) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 3211625) (lf 11745222795) (lf 11745222795)) (node (lf 35737953542185) (lf 11677564974) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133264076821) (lf 1004413778987139114) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880243) (lf 103365233573926) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698111123) (lf 1135014320695902262) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898615964) (lf 119858981978166) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1810525) (lf 860290895269298232) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 114362497499206) (lf 8389615731) (lf 8389615731))) (node (node (lf 319523) (lf 954876376337989648) (lf 319523) (lf 319523)) (node (lf 48933703852103) (lf 1117010363385823308) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 945870277333106768) (lf 16443547845) (lf 16443547845)) (node (lf 2023663) (lf 9002893914660080746552) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 2617434119) (lf 2617434119)) (node (lf 32439284441139) (lf 9150539916047970631720) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523123217) (lf 846758100181942292) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007368016167084) (lf 9002956940865608237068) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 3277173) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 864793387331960884) (lf 33539064487979) (lf 33539064487979)) (node (lf 134705007206549) (lf 12617244732) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434528969722038816768052) (lf 11409227818) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 121506572230805) (lf 119859854393420) (lf 121506572230805) (lf 121506572230805)) (node (lf 869299194305118368) (lf 138550948364346) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 121510733455517) (lf 103360469073980) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 127557308317776) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 96218610196615) (lf 94568469331996) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044949476249747652) (lf 9150566958536455831630) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 1062964968028889170) (lf 16577781927) (lf 16577781927)) (node (lf 17249050817) (lf 882808886963765308) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2885787659) (lf 3260747) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864371) (lf 9297996777246626889772) (lf 64325255864371) (lf 64325255864371)) (node (lf 63228026216531) (lf 1062930883168428052) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911023) (lf 114359142055956) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645553156100) (lf 3359103) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35738222026797) (lf 113254932774964) (lf 35738222026797) (lf 35738222026797)) (node (lf 999917328870719638) (lf 1564760) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 129754318340146) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615939732) (lf 1135024766928781398) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 97926681115943860034904130) (lf 119859653066816) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 1004423676336767044) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 134156257230956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1384615) (lf 8043681221830785957916) (lf 1384615) (lf 1384615)) (node (lf 981897982089117834) (lf 138552827412566) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132506789404873) (lf 81373255860236) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293453) (lf 7674755369545411149892) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42333143965709) (lf 3277145) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669491) (lf 136350985551916) (lf 135802102669491) (lf 135802102669491)) (node (lf 8043744303020015894674) (lf 990883183862710310) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347153) (lf 6936804515414115024916) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1237141) (lf 1135014320024813612) (lf 1237141) (lf 1237141)) (node (lf 68723570810909) (lf 16107044916) (lf 68723570810909) (lf 68723570810909)) (node (lf 50033349713947) (lf 882810542271004722) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528306077785) (lf 114361826410556) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269911) (lf 11543085072) (lf 1269911) (lf 1269911)) (node (lf 118211393167559) (lf 131954818023496) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990851) (lf 1004423676470984774) (lf 1990851) (lf 1990851)) (node (lf 1056879) (lf 9003001997752602951730) (lf 1056879) (lf 1056879))) (node (node (lf 129205167038635) (lf 92364077432872) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 765688908842614796) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052578913616040) (lf 134149814779916) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3473695) (lf 8707854102468317904964) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 9003056058540317540434) (lf 1138823)) (node (lf 1433647) (lf 7822320299542938452008) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 990868890211549196) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792233005) (lf 7453376395475658784780) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892968591) (lf 3244397) (lf 13892968591) (lf 13892968591)) (node (lf 106115288719529) (lf 9150539919346505515054) (lf 106115288719529) (lf 106115288719529)) (node (lf 64327672045637) (lf 1004418177033715754) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 11140792358) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8043618171440365453450) (lf 981891933633462330) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 864793388137316410) (lf 516143) (lf 516143)) (node (lf 68725718605901) (lf 909828286174543928) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599027) (lf 127556637229126) (lf 16980599027) (lf 16980599027))) (node (node (lf 1409192) (lf 1117009263874179088) (lf 1409192) (lf 1409192)) (node (lf 57729796874309) (lf 16643981388) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 990906273606893648) (lf 7449944167) (lf 7449944167)) (node (lf 1958079) (lf 8560226100085774745656) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1368199) (lf 3227973) (lf 1368199) (lf 1368199)) (node (lf 92487031301390908245950482) (lf 136350717116456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843418129) (lf 1004411578487455764) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135039063399366828) (lf 8560280119092047478796) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 12482723892) (lf 103916399648923) (lf 103916399648923)) (node (lf 1098999269653364884) (lf 14966882372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641320661) (lf 8560172049193664806954) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88521223348365) (lf 138551552344140) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 9150485886046581620800) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 121510666338460) (lf 1062952873400983612) (lf 121510666338460) (lf 121510666338460)) (node (lf 68726792364093) (lf 127557442535506) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 100617059360903) (lf 10469408796) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979623499) (lf 117661971955796) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642343) (lf 122610311200856) (lf 66528037642343) (lf 66528037642343)) (node (lf 1157563659344281792) (lf 8560181066288524214332) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 10403029131) (lf 3490127) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286613) (lf 9298023798844391161900) (lf 33538930286613) (lf 33538930286613)) (node (lf 102158438002440724053245970) (lf 12819152934) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 127553281785876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116558702747794) (lf 3539327) (lf 116558702747794) (lf 116558702747794)) (node (lf 33539064504349) (lf 131948912148532) (lf 33539064504349) (lf 33539064504349)) (node (lf 48934106603593) (lf 14967079004) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 108863999754296) (lf 7986667575) (lf 7986667575))) (node (node (lf 270351) (lf 16107724912) (lf 270351) (lf 270351)) (node (lf 97926681115943859833552900) (lf 954873077803089992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 1062972120760156228) (lf 942187) (lf 942187)) (node (lf 141304224522429) (lf 7674737345251296985138) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15637749927) (lf 10469605404) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921925) (lf 136355548954736) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388489) (lf 91268860657676) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457297) (lf 8707773037675025088580) (lf 3457297) (lf 3457297)))) (node (node (node (lf 81000834017453136196747268) (lf 3178845) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135801968418983) (lf 95662612316206) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 1099000915765919782) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837136) (lf 7453367392674450538516) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1515669) (lf 109964249595956) (lf 1515669) (lf 1515669)) (node (lf 139101174472891) (lf 7379562420672666271798) (lf 139101174472891) (lf 139101174472891)) (node (lf 138003542139091) (lf 1004411580500721714) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 127555966140476) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237135) (lf 900825483422728208) (lf 1237135) (lf 1237135)) (node (lf 118210990497927) (lf 954876376337989708) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 1099000917913403462) (lf 7852597349) (lf 7852597349)) (node (lf 974943) (lf 7748479288848530505784) (lf 974943) (lf 974943))) (node (node (lf 1053937981860438154) (lf 7084369471799921393704) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 59929625468997) (lf 801717705861644300) (lf 59929625468997) (lf 59929625468997)) (node (lf 7181262891) (lf 7453313345080875483148) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 9003074065242245660740) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597579) (lf 3440955) (lf 1099005860212703320) (lf 1597579)) (node (lf 131403384971407) (lf 9298059825442386935848) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 1098983321835044876) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091627) (lf 909804096448970764) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1225023080250851340) (lf 3285391) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 136901614297257) (lf 9298276001523035996206) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510330785989) (lf 1062942977796333610) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867109) (lf 6936804525309719674918) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 51129237020685) (lf 1135014320964337722) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 9298023806540972556346) (lf 1564847) (lf 1564847)) (node (lf 51132995575837) (lf 1062972119954849848) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846315739) (lf 115462277578826) (lf 16846315739) (lf 16846315739))) (node (node (lf 1867948) (lf 16107044880) (lf 1867948) (lf 1867948)) (node (lf 13490512069) (lf 7896161339924160348238) (lf 13490512069) (lf 13490512069)) (node (lf 6912794663) (lf 1062972121565462608) (lf 6912794663) (lf 6912794663)) (node (lf 8658067577) (lf 9002956965054864048184) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 11208417415) (lf 11208417415)) (node (lf 133603213598867) (lf 837764092583641132) (lf 133603213598867) (lf 133603213598867)) (node (lf 131955422773448) (lf 1004417076045676564) (lf 131955422773448) (lf 131955422773448)) (node (lf 7449731119) (lf 91269397528596) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 3219847) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 105558217064500) (lf 138001260109995) (lf 138001260109995)) (node (lf 48934106587207) (lf 14966931530) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641205973) (lf 1098971775352111146) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121506840682637) (lf 1117005970372755534) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 1116998268757835840) (lf 614467) (lf 614467)) (node (lf 138553297895580) (lf 1004413780731969604) (lf 138553297895580) (lf 138553297895580)) (node (lf 114852565098911132447113276) (lf 15570108504) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1035923583082487942) (lf 102265050841116) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99740291179273090748661770) (lf 136353669906516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500509225) (lf 134155384815704) (lf 66527500509225) (lf 66527500509225)) (node (lf 3285391) (lf 1044938474623008828) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624270987) (lf 3260753) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950966136882) (lf 9150485875051465343020) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 133605092925651) (lf 1004406082137194534) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323242088) (lf 7305712375291212873748) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1237127) (lf 900827138327379996) (lf 1237127) (lf 1237127)) (node (lf 35738221977645) (lf 13825065012) (lf 35738221977645) (lf 35738221977645)) (node (lf 12691900403601495457864) (lf 15839256684) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16712130743) (lf 12348751928) (lf 16712130743) (lf 16712130743))) (node (node (lf 778267) (lf 1135043453861691459) (lf 778267) (lf 778267)) (node (lf 125358554259650) (lf 7896161336625625464904) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925349) (lf 1004413780866187334) (lf 1925349) (lf 1925349)) (node (lf 139104127525053) (lf 7748569357542543196210) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 105013293342740) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803241) (lf 107761535320076) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277077) (lf 945863679793578052) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11543879818) (lf 3318163) (lf 11543879818) (lf 11543879818)) (node (lf 9076653868811560468630) (lf 8855256906177794457646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972369429) (lf 1004400584847409194) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679251) (lf 8707745989688981749780) (lf 7852679251) (lf 7852679251))) (node (node (lf 3959660571) (lf 1597492) (lf 3959660571) (lf 3959660571)) (node (lf 106115557073053) (lf 8043681236124437119030) (lf 106115557073053) (lf 106115557073053)) (node (lf 138003407855819) (lf 97862910935090) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185273) (lf 111063828348996) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1826959) (lf 981894675969933328) (lf 1826959) (lf 1826959)) (node (lf 7896134315035445444742) (lf 1080977167783411788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564549) (lf 111057050468426) (lf 7852564549) (lf 7852564549)) (node (lf 2105591) (lf 7305793459875714990136) (lf 2105591) (lf 2105591))) (node (node (lf 59927477723179) (lf 100066832859176) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695823) (lf 882810539720867852) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 8707691942095406694412) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 8117504252211544850506) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3408175) (lf 9003056054142271029322) (lf 90117)) (node (lf 15906218155) (lf 7379562412976084877352) (lf 15906218155) (lf 15906218155)) (node (lf 114912858300615) (lf 909804096918732812) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 7674728317161321299980) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3309923) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558569) (lf 8043681231726390607918) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327135158293) (lf 882798991828877354) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 93469628776486) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550643867) (lf 107214598144054) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898730668) (lf 1116992771199696950) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 9224371956933029675162) (lf 1062947375842844722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315186360) (lf 127556503011396) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1319069) (lf 622608) (lf 1319069) (lf 1319069)) (node (lf 44535120453701) (lf 1117009263874179148) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 1062960569982378058) (lf 16443613413) (lf 16443613413)) (node (lf 2056431) (lf 8117450199120411656248) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 113260972589096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434573) (lf 9932890132) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091565) (lf 8707800028486463782924) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3422724115) (lf 3539313) (lf 3422724115) (lf 3422724115)) (node (lf 16711622825) (lf 12214255668) (lf 16711622825) (lf 16711622825)) (node (lf 134704470319253) (lf 12819300408) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434676557187077582389332) (lf 107763548586026) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85837127663781805736280076) (lf 113262784528460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 117660227125306) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12839492372788973043740) (lf 1004413780195098684) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9298289549712696230074) (lf 115462680232016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88859811120682653817520134) (lf 7822176177757792567324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 117661569302606) (lf 14027399365) (lf 14027399365)) (node (lf 16040911047) (lf 990907373118521426) (lf 16040911047) (lf 16040911047)) (node (lf 8657969217) (lf 9003074058645175894072) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1646761) (lf 3162443) (lf 1646761) (lf 1646761)) (node (lf 1089973376620322962) (lf 7084369473998944649260) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16107839688) (lf 990873288258060308) (lf 16107839688) (lf 16107839688)) (node (lf 16040943823) (lf 107762072190996) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981059645553156114) (lf 3473789) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9224227823600260169882) (lf 954873077803057204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804116164759) (lf 14093639762) (lf 135804116164759) (lf 135804116164759)) (node (lf 1117027414004498644) (lf 11946098738) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 121508719730829) (lf 1135023667417153620) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 9150539929242110165056) (lf 1728707) (lf 1728707)) (node (lf 1827035) (lf 107758515585092) (lf 1827035) (lf 1827035)) (node (lf 139105067180253) (lf 134155183489116) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 162731479343142) (lf 105563585773596) (lf 162731479343142) (lf 162731479343142)) (node (lf 129206509461643) (lf 9150566962934502342742) (lf 129206509461643) (lf 129206509461643)) (node (lf 108807751488355205487591464) (lf 1062977062656868447) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178765) (lf 8117459212916736180292) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1155085) (lf 3178841) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 117659287601196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410953375891) (lf 1004418176765280294) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192074449) (lf 8117369114535909539860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159239) (lf 1135014319756378152) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 981902372551442484) (lf 68723839311901) (lf 68723839311901)) (node (lf 1549304248486494280) (lf 16375513183) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 16577650871) (lf 107764756545596) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319055) (lf 954855485616750608) (lf 1319055) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 9298113886230101524552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 108858027212870) (lf 1892547) (lf 1892547)) (node (lf 9335178535360133824700) (lf 8117513246216660074546) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 96218878664843) (lf 9298275991627431346204) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928551710733) (lf 129755190755423) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855486620552901755048) (lf 120955675049996) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490077) (lf 1062957271447437380) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 1044950569250914386) (lf 155659)) (node (lf 15906349229) (lf 9150449844055423057960) (lf 15906349229) (lf 15906349229)) (node (lf 114912858267791) (lf 1004418175020449804) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930637) (lf 8560172032700990390284) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706443) (lf 3260777) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023605) (lf 1080959575597350958) (lf 66524816023605) (lf 66524816023605)) (node (lf 64327403610181) (lf 936842187357421610) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315731) (lf 107763280150566) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550627467) (lf 927848738104918074) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 9150566945342316298294) (lf 532543) (lf 532543)) (node (lf 51133398294605) (lf 882806688410271800) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615707) (lf 115462009143366) (lf 8389615707) (lf 8389615707))) (node (node (lf 352291) (lf 13825064976) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 14630469708) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007269) (lf 1004418179583852624) (lf 2007269) (lf 2007269)) (node (lf 2023647) (lf 7674755362948341383224) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (node (lf 32439150206995) (lf 9298113868637915480104) (lf 32439150206995) (lf 32439150206995)) (node (lf 62127843434513) (lf 882786897200971796) (lf 62127843434513) (lf 62127843434513)) (node (lf 1080994218402152620) (lf 990868890010189836) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10403094675) (lf 3309941) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 900822184887795764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704470204565) (lf 14966816828) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 127554758180906) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 103914386186381) (lf 1597516) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151800) (lf 9298276008120105762874) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139103053766813) (lf 122608163684412) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366109) (lf 129756331606096) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 127005338443943) (lf 900805692213329948) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 131955220676686) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1062972121699680338) (lf 15503777959) (lf 15503777959)) (node (lf 17249018097) (lf 9002893916859104002108) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 5033271307) (lf 3293515) (lf 5033271307) (lf 5033271307)) (node (lf 33538661834773) (lf 7379562415175108132908) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033618214931) (lf 1062972117538930708) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040714415) (lf 115458653700116) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537312403) (lf 3383707) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026781) (lf 116553870311476) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108007568553951382) (lf 778328) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147507) (lf 134152364916786) (lf 8121147507) (lf 8121147507))) (node (node (lf 8117414157133615939724) (lf 14631329882) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926090784102505085681668) (lf 136352327729216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942181) (lf 1044942872669577284) (lf 942181) (lf 942181)) (node (lf 141304224719069) (lf 6936804531906789441586) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15637749927) (lf 109961632350236) (lf 15637749927) (lf 15637749927)) (node (lf 1053955576127045770) (lf 131956025983066) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789404841) (lf 7231790286609372577804) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326221) (lf 7748542345840383574084) (lf 3326221) (lf 3326221)))) (node (node (node (lf 42334217707533) (lf 3342681) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107859607) (lf 138550008840236) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 1004423674323501094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107210014928) (lf 7231970434992514236436) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12416376981) (lf 13087653934) (lf 12416376981) (lf 12416376981)) (node (lf 68723570745373) (lf 16643981364) (lf 68723570745373) (lf 68723570745373)) (node (lf 104576584825608357357961242) (lf 882803389875388466) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077753) (lf 115461338054716) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269903) (lf 5100699664) (lf 1269903) (lf 1269903)) (node (lf 127007486189767) (lf 136352864600136) (lf 127007486189767) (lf 127007486189767)) (node (lf 1089999768121016514) (lf 1044943972181205062) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1056863) (lf 7231970454783723536440) (lf 1056863) (lf 1056863))) (node (node (lf 102816082649227) (lf 954855485616848936) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625501773) (lf 12818939916) (lf 59929625501773) (lf 59929625501773)) (node (lf 1925227) (lf 7231925394598193938444) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 9003002007648207601732) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1062970465587003480) (lf 1204359)) (node (lf 11142328850567594852366) (lf 8043681228427855724584) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532684431) (lf 1044912086343999500) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824881924623630630988) (lf 8707754992490189996044) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 927837190347636870) (lf 3260781) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12953526455) (lf 9150566940944269787182) (lf 12953526455) (lf 12953526455)) (node (lf 51132995510293) (lf 93464864423978) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 127554489745446) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 13087752250) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 7822284280641524072506) (lf 1581247) (lf 1581247)) (node (lf 51133398229021) (lf 1004418177973239864) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599019) (lf 129755660517446) (lf 16980599019) (lf 16980599019))) (node (node (lf 15302230184) (lf 1135023662652096528) (lf 15302230184) (lf 15302230184)) (node (lf 57730333745221) (lf 16912449612) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 1004423677142073424) (lf 7986815079) (lf 7986815079)) (node (lf 1827007) (lf 8707800052675719594040) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1630343) (lf 3260741) (lf 1630343) (lf 1630343)) (node (lf 92487031319405306755432466) (lf 138549740404776) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843385361) (lf 909808494965243924) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211023) (lf 8707854071681992327180) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 1080966172666970164) (lf 138001394393267) (lf 138001394393267)) (node (lf 1098995421161226388) (lf 13288333382) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576213) (lf 9002893906963499352106) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914654638229) (lf 963883583041880142) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 9298059838636526469184) (lf 1597507) (lf 1597507)) (node (lf 1135028616763703452) (lf 891820484734795844) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658419804) (lf 129756465823826) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 127005875364007) (lf 1080949679992504348) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 119860995244116) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 127550328922200) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162371) (lf 7748542341442337062972) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11476770955) (lf 3178833) (lf 11476770955) (lf 11476770955)) (node (lf 64325524332597) (lf 900814488574951468) (lf 64325524332597) (lf 64325524332597)) (node (lf 102158438020455122562727954) (lf 14966636582) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926084186217) (lf 129752305074196) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1237015) (lf 1597456) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 138546787221556) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526426882133) (lf 15570821224) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130803) (lf 111063023042616) (lf 16712130803) (lf 16712130803))) (node (node (lf 778273) (lf 16644595832) (lf 778273) (lf 778273)) (node (lf 1026937276696404162) (lf 13422395464) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 942147) (lf 1098986074036666436) (lf 942147) (lf 942147)) (node (lf 139104664527069) (lf 8117459203021131530290) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1515689) (lf 113260167282716) (lf 1515689) (lf 1515689)) (node (lf 51132727140427) (lf 138554572243056) (lf 51132727140427) (lf 51132727140427)) (node (lf 132506789388457) (lf 97865930522636) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490065) (lf 9002920942854914785348) (lf 3490065) (lf 3490065)))) (node (node (node (lf 95118293049483) (lf 3244381) (lf 95118293049483) (lf 95118293049483)) (node (lf 7010591510958326464662) (lf 954858784151732270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133264076883) (lf 12819185706) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153054011731804368) (lf 7748515297854340235284) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1515681) (lf 113262784528436) (lf 1515681) (lf 1515681)) (node (lf 103916399599773) (lf 7822284278442500816950) (lf 103916399599773) (lf 103916399599773)) (node (lf 121510733439131) (lf 1004413779524010034) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950812216) (lf 129754989428796) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1564823) (lf 954868679756480528) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 963883575726948428) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258181) (lf 936859779543466058) (lf 7047258181) (lf 7047258181)) (node (lf 909407) (lf 846777890921480248) (lf 909407) (lf 909407))) (node (node (lf 1053944578930204810) (lf 7379517376979811090472) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 51132458639373) (lf 860288693293219852) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 7674674273965792755724) (lf 16040960235) (lf 16040960235)) (node (lf 3326247) (lf 8707773038774536716358) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597587) (lf 3506491) (lf 1099008059235991640) (lf 1597587)) (node (lf 131403384938639) (lf 954855485617045544) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 1099000914021089292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873069) (lf 8117477196528920117260) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10035389081661512728588) (lf 3375473) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16711622839) (lf 837769590141796404) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 1062972119015325738) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 846767995316830246) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 51131384569877) (lf 900827140743299136) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 109963645616186) (lf 1581121) (lf 1581121)) (node (lf 68725718556701) (lf 1099000916973879352) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846315707) (lf 13556711498) (lf 16846315707) (lf 16846315707))) (node (node (lf 1368103) (lf 16643981328) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 8043735292514105196622) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 1099000918584492112) (lf 16040927463) (lf 16040927463)) (node (lf 8658067569) (lf 1044936275599753272) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 102266796662930) (lf 864785690750517292) (lf 102266796662930) (lf 102266796662930)) (node (lf 14027440328) (lf 945837291984273428) (lf 14027440328) (lf 14027440328)) (node (lf 16175194347) (lf 93468420816916) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 954868679756480564) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 65426915254355) (lf 13960208464) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664461525) (lf 101167015591986) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121508719763613) (lf 1135020368882270286) (lf 121508719763613) (lf 121508719763613)) (node (lf 680003) (lf 7822347334334842257472) (lf 680003) (lf 680003)) (node (lf 1826911) (lf 936856481008582724) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 15838576728) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1035927981128999046) (lf 9150422815860589019164) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99740291233316286277107722) (lf 138552693194836) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807751488355205487820872) (lf 1044956066809110620) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293443) (lf 1098981670956761148) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11476885643) (lf 3162451) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 9298059827641410191404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211795902611) (lf 882796792805621798) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323242064) (lf 7453286327881157722132) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1499287) (lf 13087506460) (lf 1499287) (lf 1499287)) (node (lf 35738221977629) (lf 981901273039798324) (lf 35738221977629) (lf 35738221977629)) (node (lf 1549287205854937160) (lf 15838576735) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16577880279) (lf 120958627840056) (lf 16577880279) (lf 16577880279))) (node (node (lf 778255) (lf 1135043458626453624) (lf 778255) (lf 778255)) (node (lf 47834058006599) (lf 8043735289215570313288) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 936857580520210502) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 936846584934170674) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 32438747504683) (lf 119857237147676) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710789) (lf 105015306608690) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789159081) (lf 111060070252556) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293461) (lf 8117513256112264724548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 94568470126730) (lf 3514795) (lf 94568470126730) (lf 94568470126730)) (node (lf 1515577) (lf 9150404811357684154414) (lf 1515577) (lf 1515577)) (node (lf 51132995625029) (lf 1004403883382341674) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 7748542319452104507412) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107144219) (lf 138546787147828) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472877) (lf 109963377180726) (lf 139101174472877) (lf 139101174472877)) (node (lf 120410684874907) (lf 122607492595762) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284712) (lf 114362363281476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8191210140627507527822) (lf 13422362640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 963886874261880908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 122609103208522) (lf 15906709733) (lf 15906709733)) (node (lf 2105583) (lf 7453367412465659838520) (lf 2105583) (lf 2105583))) (node (node (lf 59926403964941) (lf 9150404808059149271080) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523139655) (lf 882782499154460684) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 7305757406889440149516) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 8707800062571324244042) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 9003074068540780544074) (lf 155653)) (node (lf 130304812884139) (lf 864783492532666408) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967755) (lf 936825694683004940) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 7748515293456293724172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301739535) (lf 3342691) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023607) (lf 109962840309806) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133264076869) (lf 1004410480452206634) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443662515) (lf 97867675353126) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698127515) (lf 13087719478) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730652) (lf 9150539923744552026166) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9224371956933029609626) (lf 1062972119552196658) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410180968632) (lf 129755526299716) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12953329821) (lf 131948912148496) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964805) (lf 1135023662652096588) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 1062972121162809418) (lf 15906676933) (lf 15906676933)) (node (lf 2056415) (lf 8560172056890246201400) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 116559507521576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523155985) (lf 14966489108) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127590573) (lf 945832893468000268) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570207763) (lf 3178869) (lf 5570207763) (lf 5570207763)) (node (lf 1116998273120780456) (lf 1080963973643681844) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 134705007206597) (lf 14966784056) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187077582389300) (lf 111062083518506) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 86322065875085) (lf 116553870311459) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171361) (lf 119859250413626) (lf 106115557171361) (lf 106115557171361)) (node (lf 12839492372788570325020) (lf 936852082962071612) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 2072701) (lf 13959364688) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120685952352403462) (lf 9297915703657241051164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012101) (lf 9150548944137946316878) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 1004423677276291154) (lf 16040911015) (lf 16040911015)) (node (lf 17249050873) (lf 7305793462074738245692) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13423149190) (lf 3195211) (lf 13423149190) (lf 13423149190)) (node (lf 33538930286643) (lf 9150404810258172526636) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728595) (lf 1004423673115541524) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 108861583835156) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981059645083369476) (lf 3506557) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548349) (lf 13422362676) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 14966997074) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980628) (lf 120958225186866) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6936696433977169445004) (lf 14362894422) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 9298113881832055013440) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 122608700555332) (lf 1827031) (lf 1827031)) (node (lf 139105067180221) (lf 129757942218856) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 162734700691497) (lf 9150449837458353291292) (lf 162734700691497) (lf 162734700691497)) (node (lf 129207314768011) (lf 131955757547606) (lf 129207314768011) (lf 129207314768011)) (node (lf 108807751488355205353373736) (lf 1099008064269221996) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244301) (lf 8707755023276515573828) (lf 3244301) (lf 3244301)))) (node (node (node (lf 15944059559947) (lf 3211609) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107957927) (lf 119858310889516) (lf 101717107957927) (lf 101717107957927)) (node (lf 133605092909203) (lf 91265841168422) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303419347177) (lf 8560090972305744085012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429642887) (lf 107213927055404) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 14362001460) (lf 33538661785629) (lf 33538661785629)) (node (lf 1794139) (lf 16376389748) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 108864268189756) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1564833) (lf 11274616848) (lf 1564833) (lf 1564833)) (node (lf 98531217821732469624815622) (lf 117661166649416) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 122608834773062) (lf 1990891) (lf 1990891)) (node (lf 9445872510601273245884) (lf 990889780731117618) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 129204361732267) (lf 864783491727261736) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132727140421) (lf 666609717040283660) (lf 51132727140421) (lf 51132727140421)) (node (lf 9150634525732254580904) (lf 127552744914956) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522845) (lf 1098986069003272260) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 1098993765584666706) (lf 286739)) (node (lf 15906218125) (lf 9298023796645367906344) (lf 15906218125) (lf 15906218125)) (node (lf 131405532717255) (lf 76972190007308) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930605) (lf 8707745985290935238668) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222791) (lf 3309929) (lf 11745222791) (lf 11745222791)) (node (lf 66524279119913) (lf 113261375242286) (lf 66524279119913) (lf 66524279119913)) (node (lf 48933972254741) (lf 1004417077522071594) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315699) (lf 114360350015526) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698111115) (lf 954870335869190202) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 136351656640566) (lf 516155) (lf 516155)) (node (lf 68725718605909) (lf 1004410481391730744) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615675) (lf 13288276038) (lf 8389615675) (lf 8389615675))) (node (node (lf 417827) (lf 14227767312) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 1117012562409111628) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876165) (lf 114355585351760) (lf 1876165) (lf 1876165)) (node (lf 2023615) (lf 8117477220718175928376) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1171591) (lf 3178821) (lf 1171591) (lf 1171591)) (node (lf 63225878454323) (lf 117659019165736) (lf 63225878454323) (lf 63225878454323)) (node (lf 62127843418185) (lf 1004410478975811604) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135039063399415980) (lf 1062926485121859596) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 102259682132020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1098999269653364932) (lf 13154902084) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187076642734132) (lf 134151828045866) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 121506572230797) (lf 131954482479180) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602264933595545760) (lf 7822320312737077985344) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139103053717661) (lf 990896933999181884) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727329366077) (lf 134154378182736) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100616656707719) (lf 85767007666204) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033081294923) (lf 136353267253326) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266164902) (lf 1099000918718709842) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018049) (lf 7453376421863937851452) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 5033517067) (lf 3342667) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299827) (lf 105564659515436) (lf 64325524299827) (lf 64325524299827)) (node (lf 102158438020456222141603906) (lf 1099000914557960212) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 9932832788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295408787) (lf 3408255) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311931) (lf 117653516156980) (lf 68723839311931) (lf 68723839311931)) (node (lf 1108007568553853078) (lf 1826904) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147479) (lf 103366441533496) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414155484147122316) (lf 1117012567442522202) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 138551351017536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 1062957277017636932) (lf 876647) (lf 876647)) (node (lf 141304224719037) (lf 9002857882564526833714) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12416524455) (lf 9150485866255372320796) (lf 12416524455) (lf 12416524455)) (node (lf 1053962173196812426) (lf 136354072559706) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835915945) (lf 7453151215494289850380) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375377) (lf 909834882774548548) (lf 3375377) (lf 3375377)))) (node (node (node (lf 42334217805837) (lf 3391835) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669479) (lf 9150666019036560490540) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929206032956583854226) (lf 1044926379995160614) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837160) (lf 846758099712180244) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1515671) (lf 107214597963828) (lf 1515671) (lf 1515671)) (node (lf 106115557187757) (lf 16912449588) (lf 106115557187757) (lf 106115557187757)) (node (lf 104576584825608357357895706) (lf 1004410480989077554) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528305946681) (lf 12617187388) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1564827) (lf 116553870114832) (lf 1564827) (lf 1564827)) (node (lf 113812943986823) (lf 138551887888456) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876069) (lf 1062958370959122502) (lf 1876069) (lf 1876069)) (node (lf 1007735) (lf 7305757431078695960632) (lf 1007735) (lf 1007735))) (node (node (lf 837765199746654346) (lf 11274715176) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51132727140365) (lf 9396019212) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742795) (lf 6936804511016068513804) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 8707908145663846449220) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1098999263142838360) (lf 1597575)) (node (lf 11142328850567594819598) (lf 109962437656616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092566125297862) (lf 1062926485121916940) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016382146554406048989228) (lf 7674755338759085572108) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44532435656717) (lf 3309933) (lf 44532435656717) (lf 44532435656717)) (node (lf 136902151184567) (lf 9150666020136072118318) (lf 136902151184567) (lf 136902151184567)) (node (lf 64327672045589) (lf 122606955724842) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867123) (lf 129753513033766) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944730714125) (lf 1080971125435793466) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 105565599039546) (lf 1564859) (lf 1564859)) (node (lf 68725718605853) (lf 122607895248952) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 134153707094086) (lf 16980599003) (lf 16980599003))) (node (node (lf 15302230184) (lf 14362001424) (lf 15302230184) (lf 15302230184)) (node (lf 57730333810761) (lf 1117024657037197388) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 1044949469739343952) (lf 7047274567) (lf 7047274567)) (node (lf 9445859000902036996286) (lf 945857082723811384) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 102816619585683) (lf 9298275998224501112872) (lf 102816619585683) (lf 102816619585683)) (node (lf 12396716465226540220488) (lf 1004413777510744084) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584210991) (lf 8707908114877520871436) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 1135009369000722484) (lf 103916399583387) (lf 103916399583387)) (node (lf 1098999269653250196) (lf 14966898758) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028069) (lf 891806190613872682) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121506840682645) (lf 13826023502) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 954868679756578880) (lf 565315) (lf 565315)) (node (lf 138553297944732) (lf 1004411581708681284) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672658288700) (lf 134154512400466) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 819750800968704134) (lf 7379535384781250838556) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99740291233317385855918146) (lf 9150566961834990714964) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642281) (lf 129749620613208) (lf 66528037642281) (lf 66528037642281)) (node (lf 3187075) (lf 9002920938456868274236) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624254603) (lf 3211601) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 8043681230626878980140) (lf 64325255864341) (lf 64325255864341)) (node (lf 102158438020456222074355730) (lf 1004400584578973734) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722695761) (lf 134150351650836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838921751) (lf 878294296783290396) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860077) (lf 954876376337989684) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526426882121) (lf 15570108511) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130791) (lf 114361557975096) (lf 16712130791) (lf 16712130791))) (node (node (lf 221207) (lf 16913031292) (lf 221207) (lf 221207)) (node (lf 116561655931074) (lf 1117002666804346952) (lf 116561655931074) (lf 116561655931074)) (node (lf 106994141370981130044981282) (lf 1099000917779185732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 7674755359649806499890) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15637881001) (lf 116558702215196) (lf 15637881001) (lf 15637881001)) (node (lf 59928820162635) (lf 138555109113976) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835899561) (lf 101164465455116) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522833) (lf 8117504248913009967172) (lf 3522833) (lf 3522833)))) (node (node (node (lf 94568470126730) (lf 3277149) (lf 94568470126730) (lf 94568470126730)) (node (lf 9076653869361651925142) (lf 1080959575597154350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972369477) (lf 11409285162) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153054011597586640) (lf 882786896731209748) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 101165808402580) (lf 116561319460916) (lf 101165808402580) (lf 101165808402580)) (node (lf 139100906021037) (lf 105565330604086) (lf 139100906021037) (lf 139100906021037)) (node (lf 138003542139083) (lf 936846585403932722) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 134153036005436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1826967) (lf 109956263641104) (lf 1826967) (lf 1826967)) (node (lf 118211393151111) (lf 981897974504865868) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 1004417079669555274) (lf 7852630117) (lf 7852630117)) (node (lf 115457138689183988937637950) (lf 8560136028093227171896) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1053944579064422538) (lf 819747496258879528) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 59928551661581) (lf 1004403881369075724) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 8117396131735627300876) (lf 16846266603) (lf 16846266603)) (node (lf 3375401) (lf 945864779305205830) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 106662426919046) (lf 3350935) (lf 8707908158857985982556) (lf 106662426919046)) (node (lf 855780147877691534) (lf 11274911784) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092016033906830) (lf 1004393986301149204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639725) (lf 8707773006888699510796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023081257508878) (lf 3408241) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 12953526441) (lf 864791188308672564) (lf 12953526441) (lf 12953526441)) (node (lf 121510330785941) (lf 1099000916034355242) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867061) (lf 97867943788586) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 51131384569869) (lf 13087801408) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 12482871354) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68725718491165) (lf 882808887433527356) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250203) (lf 120959835799626) (lf 16846250203) (lf 16846250203))) (node (node (lf 30239724216359) (lf 16912449552) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 116562057658446) (lf 14027399367) (lf 14027399367)) (node (lf 16577798375) (lf 115461539430482) (lf 16577798375) (lf 16577798375)) (node (lf 8658067521) (lf 1098979471933505592) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 133053390700723) (lf 94563100688428) (lf 133053390700723) (lf 133053390700723)) (node (lf 131955422773448) (lf 1004418175557320724) (lf 131955422773448) (lf 131955422773448)) (node (lf 16175194343) (lf 97866467393556) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 12885426228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 65426781003847) (lf 13959422032) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513108) (lf 103366038880306) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 103914386137229) (lf 981901280086278228) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 113262583201856) (lf 1614019) (lf 1614019)) (node (lf 778331) (lf 1004417079266902084) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 16375513176) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1035927981531652230) (lf 7379562406379015110684) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 9150666041026793046100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205487820840) (lf 1062970465587028060) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3318163) (lf 9003056046445689634876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624369291) (lf 3195219) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950966136852) (lf 11543347244) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 133605361361107) (lf 1004410480183771174) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323209296) (lf 7674647256766074994708) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1761431) (lf 878304193193394216) (lf 1761431) (lf 1761431)) (node (lf 68723839311925) (lf 14227767348) (lf 68723839311925) (lf 68723839311925)) (node (lf 1549304248486510676) (lf 15839518828) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16577880247) (lf 127555697705016) (lf 16577880247) (lf 16577880247))) (node (node (lf 86441664369572614215221262) (lf 900805692213133328) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 116561655005256) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876163) (lf 1004417079401119814) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131196) (lf 8117504239017405317170) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 90068884478223274941366282) (lf 131951865233436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 105015977697340) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835670185) (lf 114358605185036) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326229) (lf 8707809066472044118084) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11544002701) (lf 3162467) (lf 11544002701) (lf 11544002701)) (node (lf 35737953558581) (lf 8855274920576303972398) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327672045651) (lf 860290894329774122) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 8707773011286746021908) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107389979) (lf 138551552344116) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472861) (lf 9150485880549023481910) (lf 139101174472861) (lf 139101174472861)) (node (lf 138003407855771) (lf 990889780932476978) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360888) (lf 115461874925636) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214830097) (lf 1117002666804314128) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 981901273039798348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 990902975072010314) (lf 16443580645) (lf 16443580645)) (node (lf 2105567) (lf 7674728341350577111096) (lf 2105567) (lf 2105567))) (node (node (lf 59927477723149) (lf 7379535391378320605224) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028197556295) (lf 1004410478438940684) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 7748479264659274694668) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 8707809069770579001418) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90119) (lf 3162419) (lf 8707854109065387671632) (lf 90119)) (node (lf 130303739125901) (lf 7822284270745919422504) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858300559) (lf 1004417075508805644) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 882782498684698636) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3178857) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136297) (lf 9150485876150976970798) (lf 66524279136297) (lf 66524279136297)) (node (lf 64327672078421) (lf 1004411579963850794) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880275) (lf 101166210285606) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550627475) (lf 1116999922186387510) (lf 12550627475) (lf 12550627475)) (node (lf 1135011022429847708) (lf 117659958689846) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 9224371956382669815962) (lf 1099000916571226162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 134153572876356) (lf 2056315) (lf 2056315))) (node (node (lf 1581217) (lf 136347495530512) (lf 1581217) (lf 1581217)) (node (lf 57729259987013) (lf 14362001484) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941733) (lf 1099000918181838922) (lf 1941733) (lf 1941733)) (node (lf 2056383) (lf 8707746009480191049784) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 8855392010868080934952) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 1004400583371014164) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135039063399416036) (lf 8707809035685718540300) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5570453523) (lf 3195253) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 1135007169977434164) (lf 1531963) (lf 1531963)) (node (lf 121510330671253) (lf 12819333180) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187077582258228) (lf 114360618450986) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 103914386186389) (lf 116561319460940) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197728441) (lf 9150566947541339553850) (lf 141300197728441) (lf 141300197728441)) (node (lf 139103053766869) (lf 1004418178241675324) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732019293) (lf 120960238452816) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 100617059377319) (lf 7379472334386467536924) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638077641) (lf 119860592590926) (lf 15638077641) (lf 15638077641)) (node (lf 16577781959) (lf 1044950569250971730) (lf 16577781959) (lf 16577781959)) (node (lf 17249050865) (lf 7748515319844572790844) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1138699) (lf 3244363) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 7084387488397454164012) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033618231379) (lf 1044916484390510612) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 111060607123476) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840616371454885892) (lf 3539325) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026805) (lf 1135017065582231604) (lf 35738222026805) (lf 35738222026805)) (node (lf 1108007568553951430) (lf 720959) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135043461982748884) (lf 127555295051826) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 8117288054694580748428) (lf 1117010368419266646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 117660629778496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 990899676537126980) (lf 1827023) (lf 1827023)) (node (lf 139105067049149) (lf 134155988795496) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12416524455) (lf 900805692481929244) (lf 12416524455) (lf 12416524455)) (node (lf 1053962173398212802) (lf 136353804124246) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803303) (lf 1099008066416705644) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260685) (lf 9002902928456405270596) (lf 3260685) (lf 3260685)))) (node (node (node (lf 24740957921293) (lf 3227993) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107957911) (lf 131952938975276) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929206034056162730178) (lf 122606687289382) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507057856721) (lf 9002812830075578630164) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429905047) (lf 13087637548) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810925) (lf 14630469684) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398278219) (lf 846774592856358962) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 111063291478076) (lf 2039929) (lf 2039929))) (node (node (lf 1826977) (lf 900814488306286608) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 119860189937736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 990900776048754758) (lf 1925315) (lf 1925315)) (node (lf 1056891) (lf 8560280139982768406578) (lf 1056891) (lf 1056891))) (node (node (lf 102815948431499) (lf 900812289283096616) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928820162629) (lf 747674510333100044) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579047833768) (lf 129751768203276) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3359007) (lf 8560280149878373056580) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 9003002015344788996178) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 900812289551695912) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 113813078204559) (lf 122604942458892) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722466349) (lf 9002893890470824935436) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892706439) (lf 3178861) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023593) (lf 9150512897748741242926) (lf 66524816023593) (lf 66524816023593)) (node (lf 64327403610133) (lf 945860936517435434) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 115459861659686) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698373275) (lf 963877535123947578) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 7379562422871689527354) (lf 516151) (lf 516151)) (node (lf 51133398294557) (lf 1004411580903374904) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 120959567364166) (lf 8255135803) (lf 8255135803))) (node (node (lf 15369347241) (lf 1080980466318344208) (lf 15369347241) (lf 15369347241)) (node (lf 48933703852101) (lf 16107044940) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 122609505861712) (lf 1892455) (lf 1892455)) (node (lf 1958111) (lf 8707773031077955321912) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1237127) (lf 3195205) (lf 1237127) (lf 1237127)) (node (lf 63225878470707) (lf 131952670539816) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535388905489) (lf 891794096455729172) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135037413930598572) (lf 1098955282677694476) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 954865381221548084) (lf 103916399648939) (lf 103916399648939)) (node (lf 990909030104334484) (lf 13154115652) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028083) (lf 828755795830571050) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 121508719730843) (lf 136352529055820) (lf 121508719730843) (lf 121508719730843)) (node (lf 1153027620231151776) (lf 109964048269376) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 138553297944788) (lf 990895278490615868) (lf 138553297944788) (lf 138553297944788)) (node (lf 68727329235005) (lf 14093582418) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 127005875314855) (lf 954848888547082268) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829174317131) (lf 8043744303011894837332) (lf 58829174317131) (lf 58829174317131)) (node (lf 1908841) (lf 120952655151192) (lf 1908841) (lf 1908841)) (node (lf 17248952513) (lf 891816086218522684) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597722763) (lf 3359055) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 9150449846254446313516) (lf 64324987412501) (lf 64324987412501)) (node (lf 102157552558725185994768402) (lf 1004396186532397094) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 120956211920916) (lf 1974385) (lf 1974385))) (node (node (lf 14295474325) (lf 3506559) (lf 14295474325) (lf 14295474325)) (node (lf 33539064504365) (lf 622644) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798001593970114710) (lf 14764728412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 107764488110136) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414157133615890572) (lf 1135026965952036954) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926681115941660810297348) (lf 9298276011418640646208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 1062957271447494724) (lf 942183) (lf 942183)) (node (lf 141304224653533) (lf 8707746006181656166450) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 128105521160359) (lf 9298059818845317169180) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634058124478159274122) (lf 138553095848026) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803301) (lf 8707529812508821061644) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408145) (lf 8117477227315245695044) (lf 3408145) (lf 3408145)))) (node (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617327796375) (lf 9298276000423524368428) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929206034056095482002) (lf 1062972118746890278) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1085498367919587536) (lf 9002857866071852417044) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1319061) (lf 107214866432052) (lf 1319061) (lf 1319061)) (node (lf 106115557187741) (lf 1135039055815114804) (lf 106115557187741) (lf 106115557187741)) (node (lf 121510733439179) (lf 891810589130145842) (lf 121510733439179) (lf 121510733439179)) (node (lf 66527500640313) (lf 120958896275516) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1826971) (lf 426000) (lf 1826971) (lf 1826971)) (node (lf 127008023060679) (lf 9298276015816687157320) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 1062972120894373958) (lf 7315726437) (lf 7315726437)) (node (lf 1007711) (lf 7674692312553558081592) (lf 1007711) (lf 1007711))) (node (node (lf 1053944579064430763) (lf 1134999473396023336) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 59928820162573) (lf 14966423564) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 7231952416195958210572) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 9003056050843736145988) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 1062977062656868440) (lf 1204363)) (node (lf 96218744414351) (lf 9150485872852442087464) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 1062972117002059788) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824868412175078228012) (lf 7748542315054057996300) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10035389081661512728588) (lf 3342701) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12416639145) (lf 9298239972726016966702) (lf 12416639145) (lf 12416639145)) (node (lf 64327135043605) (lf 1004423674591936554) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 134151559610406) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 33537050976269) (lf 1116999922454822970) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 9150449853951027707962) (lf 1564855) (lf 1564855)) (node (lf 68725718556749) (lf 1044936275599810616) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980598971) (lf 114362765934666) (lf 16980598971) (lf 16980598971))) (node (node (lf 1867944) (lf 14630469648) (lf 1867944) (lf 1867944)) (node (lf 114912455614661) (lf 1135043453861691468) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 1062963868517261392) (lf 7047274535) (lf 7047274535)) (node (lf 2105473) (lf 8117513249515194957880) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 819749693805723692) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595529) (lf 936830092729516052) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449927759) (lf 9003074034455920082956) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 900825483422728244) (lf 102816351084699) (lf 102816351084699)) (node (lf 1761367) (lf 13556768842) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 1044928579018358826) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 103914654638221) (lf 1080977167783411747) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 12885524544) (lf 581699) (lf 581699)) (node (lf 1135028616763703452) (lf 909834883244310596) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672121417788) (lf 14764703832) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1035927981531660455) (lf 837755297698627612) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 99739700883462732043010058) (lf 131955623329876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129453998121) (lf 129757338239064) (lf 62129453998121) (lf 62129453998121)) (node (lf 3219847) (lf 945859281747066940) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476787339) (lf 3244369) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299797) (lf 109962706092076) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410953392339) (lf 1004403883113906214) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991999184976) (lf 6936777493816350752788) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1237139) (lf 878301993364799516) (lf 1237139) (lf 1237139)) (node (lf 68723570860061) (lf 963883575726948404) (lf 68723570860061) (lf 68723570860061)) (node (lf 66526426865737) (lf 15571083368) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130775) (lf 115461069619256) (lf 16712130775) (lf 16712130775))) (node (node (lf 221199) (lf 1135039060579942512) (lf 221199) (lf 221199)) (node (lf 125357748953282) (lf 113263120072776) (lf 125357748953282) (lf 125357748953282)) (node (lf 1892581) (lf 909835982755938374) (lf 1892581) (lf 1892581)) (node (lf 139104664395965) (lf 8117477217419641045042) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1908905) (lf 9298113862040845713436) (lf 1908905) (lf 1908905)) (node (lf 44535388921869) (lf 9298276037806919712880) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803273) (lf 103363488743436) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178773) (lf 8707800059272789360708) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10470137994) (lf 3293533) (lf 10470137994) (lf 10470137994)) (node (lf 9076653869361651826838) (lf 1135002771930906670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610195) (lf 14966669354) (lf 64327403610195) (lf 64327403610195)) (node (lf 1990771) (lf 8117450179329202356244) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 117660831105076) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 9150449851752004452406) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510733373595) (lf 1004417078058942514) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238713) (lf 108864805060676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1564815) (lf 954873077803057168) (lf 1564815) (lf 1564815)) (node (lf 8486466157489772093634) (lf 13825065036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693637) (lf 1004418179181199434) (lf 7315693637) (lf 7315693637)) (node (lf 2105595) (lf 9002857885863061717048) (lf 2105595) (lf 2105595))) (node (node (lf 1417261) (lf 7822239234749645635624) (lf 1417261) (lf 1417261)) (node (lf 59929625468941) (lf 846753702135431180) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726091) (lf 8560117989505461846028) (lf 15906726091) (lf 15906726091)) (node (lf 3424553) (lf 1098987168514900038) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1409392645) (lf 3375425) (lf 9003056064037875679324) (lf 1409392645)) (node (lf 1071961176664260774) (lf 1116985074618302504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 1004396185324437524) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 9002920912068589207564) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1225023081257508876) (lf 3457393) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 136902151184553) (lf 900819985864507444) (lf 136902151184553) (lf 136902151184553)) (node (lf 134704470319301) (lf 12819251250) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528305913909) (lf 101166478721066) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85835946946058649289785356) (lf 13423370312) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 116560715481146) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 12839492372788973043788) (lf 1004411581171810364) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16846250171) (lf 129755928952906) (lf 16846250171) (lf 16846250171))) (node (node (lf 56628540203047) (lf 756690502795198492) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 8855392031758801862734) (lf 15638012103) (lf 15638012103)) (node (lf 15638257863) (lf 115455096979538) (lf 15638257863) (lf 15638257863)) (node (lf 8658034801) (lf 8707854095871248138296) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1384583) (lf 3260743) (lf 1384583) (lf 1384583)) (node (lf 133053122240658) (lf 954857684640104492) (lf 133053122240658) (lf 133053122240658)) (node (lf 16107839694) (lf 81370236518420) (lf 16107839694) (lf 16107839694)) (node (lf 16175194319) (lf 101165002326036) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 1135012667535654964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 47834326425623) (lf 14966980688) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863588) (lf 107764085456946) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121506572181645) (lf 14228676692) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 116561118134336) (lf 1630403) (lf 1630403)) (node (lf 778327) (lf 945863680263340100) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 127558113624156) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1384489) (lf 864776895462899740) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 9298239993616737894484) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807456308923179341512744) (lf 1062972122370768988) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326211) (lf 7453376426261984362564) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13624500363) (lf 3227987) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 1116987273641558060) (lf 1499191) (lf 1499191)) (node (lf 120410819158163) (lf 1004411579695415334) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192107241) (lf 7748434233061047418900) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 107213658619944) (lf 12282159251) (lf 12282159251)) (node (lf 35738221912093) (lf 1080980466318344244) (lf 35738221912093) (lf 35738221912093)) (node (lf 12691900403601495457864) (lf 16375513151) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577781975) (lf 129754720993336) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319067) (lf 10469212176) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 8855392028460266979400) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925351) (lf 945864779774967878) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345000124) (lf 8560226096787239862322) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 90068884532266470469812234) (lf 136349911810076) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59929625469003) (lf 107764958093380) (lf 59929625469003) (lf 59929625469003)) (node (lf 9150666052579048063176) (lf 115458116829196) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375389) (lf 9002956971651933814852) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1171471) (lf 3195235) (lf 1171471) (lf 1171471)) (node (lf 31339772813353) (lf 9150422825756193669166) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327135158341) (lf 1004406082405629994) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 945837291514511380) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537361555) (lf 878304194132918326) (lf 10537361555) (lf 10537361555)) (node (lf 139100905906333) (lf 12214435894) (lf 139100905906333) (lf 139100905906333)) (node (lf 9224371956933029675210) (lf 1004423675128807474) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284664) (lf 13154058308) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4362346525) (lf 1135017065582231568) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 14227767372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241477) (lf 1004423676739420234) (lf 15638241477) (lf 15638241477)) (node (lf 2105535) (lf 7748515317645549535288) (lf 2105535) (lf 2105535))) (node (node (lf 12684992683) (lf 837761894768394280) (lf 12684992683) (lf 12684992683)) (node (lf 43435743043599) (lf 891789698409218060) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250187) (lf 7305793435686459179020) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 990902974870650954) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p29700 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22cc3fb4811916620428b2c6410cd9458e0818144836f06dc8b0c557032d457e354915d869e20d44554801814644ea3fac8010fe9456e0c2832ea2b3061c1975157a1ca22aa8aac035229606e28a9c58506b1454630c861f0ad5453e086906884371e5410d817aa29b00f42d5837ea2970234044801c869f0cd41a751498aba06528a3c563002a06e28a2c3170db2036c13a4e7f9c9e3bbc08b8de29ceb39d423b848f091639ca73ace7f090611fc73a4e7f9cfe125c7ec446b868611aa3f2c82b0fc928b62698a2ca28718f431d856aa2830c5c06d8272a27f03fc00e48b1916622c270fc3db07ea387a89ec7790f021d6a89dc33500460314871834e88d71a3c235513986860cf42595137820201cc0a251358f4e188c3ae51338a8a1b7c1b784cca2633c1c72a84811e6911ae05c846aa25f0d04301856aa25b08340ca512b8ac600540dd42bf862a0afa894c5ef009215540ee88850fff20743ff5127815e11b2892c0310375448e2a1854508cd44862d485a50f2908c60c68230a23f0d0c057846aa23b1c5c15f50af8f4e42ba88dc7a9065944661a1846aa22f036c13b511581060852160c3150581444e18a871705814446081814aa21f180c02f81f2a21b1e6434e873484470c64111510b8626061419451098b160662883c5730b81440e10f91018c9219142b54a538972137a1a5c3350695271e0c5804903bd25d64ba89c700ce294a875c1fb21d538ce88091031c120f6c7195103a202440c1ec8e0ca20b071c13a81bca2070f7c880ce1d1c360fc470050ff87da0fa41eb8fcea1fb1e043bb8702a1f71e6c39a50f981ba132a87bc3150d021a141614fe987c20f747f450f5804243b2879c18b009a077a878c209033143be87386c10d0612ba876c57706a143ae1fa85770bde0cd40c580490042077c3fc8350906b21e441a50e98b1a065a873c58b0d7d439643c87daa1c720dc3eec81d0fb943862ac855b0e452bde2d58af6a1bf02fc09050dd8f521d82109c6350622020c109489d917a22fc44e50db85fa43663d4832ea1af1e7418f50d5866a0f9c2bb834ca1a715d43968616a1a319ec24780a3018a08c440387d6a19f42ec3d287948df30cfc2a3854506fd1bd637a86f90f29433602681dc900f22dc40350cba19618343078b92a19729743058a6aa19315ac3578626a18f02e42374263861e098a862c33f006e02441bf50c380aa0f22400c8cb1001226e44d884ea1771c4c388856a9ff701541e54fd79e560f6c78b429586261eb414a83309c47388c7eb90bb1f91388e7fd83dd07b6388a7fdcffb07ea3852860c313066142fe0ab809aa17b1c542958760a1770f8c1ed8e028833151c0488418a17301541e650b78e32117428150b58a560bfc3b150b385f61d72858c70f01fa0aaa857c63b0f2942b62a183150e421e52855c6b70ebd42a634780b9047d053e33f856b0daa1b0a0a6c14d02be053a84ac555212a185a853c24f092e028c06350a58b3200ac1b250a3874e0112850c6410ce1427e22284ac8e0b1c5c3ca47018e0a1de4380509d8f4e1d6a84dc72b07ee185a84cc7b51059425e3ac862ca12b223c45b887ca1271cac24a86aaa12317b430a508f8bde07ec30a508d830e03d23ecc18301e91ee641987b90fb20302845c34d0c2e42264188891915a2242095c12b00e9421e09b8074a0ff1cb435547f9a0fe1fe2842c13f00ed420e3dc88a90d55420637180e704e93e6e1c88f9a9087210c83fc8b7105941f607780e902f541ee2bc8023092e0d4283cc6650cbe1e5283bc68d0e42090283ac483014a031a839c6e301ce132a3e7c735013a22f445f87cea0e322643ec47c3908622dc3e1506f8c7e19c2836c16302c2088c3c48276a0d7190411150698e2a140a833c5810325418e1a0906284d709ac33ac039037519be337877b0ce941962f683df0c2d418e301805f079502a605580a902f5418640388b711491066325841884430c6411047658a8e192c20e47638ec61ddc3b247f38a8e10623e0c7c10fe5417e3f8884190f2210244dc8cb113520e645b88428f6b1ed441c484b867a212a82ec8b70ff1416e41d8844a0b30f7c780505781ba05ea430c7b910c122262e087b78f6e222282ac5c10a9e1a8a829c57f208920ee3db883aa0a31ba46f4504f8b1a0662826c847115a217a825c6172093210c45b888ea08f16042c685871fd9411619e83a106ad212e2c484ab06b1087618c821c8f7b1ef442547ef916e1fba3fdc8ad0ff5410e2cb85c08fa316042c68e0a8c6322843e840e581c2039400e462d8c621564316504181c6037c00e40d981b2035c00e432f86260cba81fc715020a140a57bc03d0375282e1778185065d27ee40a88cb11750c8618583208d8f02b411f46c18d8e156c36049f193e20a2c13e828913f527c64f88af704fe282a4f8c281051a27c281ed03d08e612147bf503d9f0211ec7ca503b815a40e6342823ea06f05840b4814aa06b040408283cca06740cc7c783f51ef540ce1f183dd1f0d40c63bf877d025204d40bd502f82c605ac0a5502d8efe1ddc08182bea0570f642738928a0533bcc32a8ef0884f40ac8148b53084e2dda815cb8f16d210862178421131540a6216842316ad409e3bf877d204b00d401c817a9d0311d42428e80a0470cd4246834aa027408c71683f32025408e1fa83f11c55) (ReplayFast.packedGroup 6 0x48663f1881a9007205c401521783c6088290ac16b0a09484e3db887ea423069c111817104ed473e17691cea2bf02448af520f8f9620da906c5c124171edc417520981fe032c0a4513f8a8e106c0bd836d227d1c7e38f81e90581478618a91e0a40f43d400e4fa99f7639b424b8fa89faf3f5c77d52058ab2159436152038b16064a8f9c1e723e548062c38198a3ff0da41d451fd8306052a8fdc32102461f8c41351f980a601e28fbc1830289473e8d481e1065e057c0b191cea3eb058c19751f3846a00728e6c0f9239947c607f8101003947be06e84cca39b0b5c8e651ed8206444a8f5c7790f021d828f4c7cb112d213e6f18dd907b2376a200c84f0801479e1ee8f04a3cb1b6c3ca51e38c7210028f0c71b057e477e3448794a3bb06148edc7af065d47660108070a3af475c1f983e11df1475e78083dd1e39475633f86c2a3330b8c8cc51d38f5e45628e8c7a922b146a60f087770ef60b040b591a8a39f46a43c182c0a39b1c3415650578a8a415a8e5c7af0ce547261908737238f22a441051c5830201ac8d651c381960072441c1a704ee05c4835485190a2220a8e0c45721f146fe10e82230c8a07ca8dec1e50c0946ee8208276a3731ebc8d351b78e42141a8d3c187234d46d6310856aa367141c28284570a7146c606d8274a30718cc8c151af8ab608fa8d6c3212357461c04d51a983c208828d3c29d218146963f288c6a347048c3f0809aa34300c40dc50bfa17e048a8cfc5a1037146762c28352a337461c19051998f3a0c828cbc587032546560828504a32716ac1be44ed81f6145438584ec90d71f7443551918306033c0a3518f821e1c84282518d855a0764110518b82fe46263d18320a30f1f4c413518581b603d28c1c0850801460678083e91bc545fe02a807aa2fb0f9c6ec517b8e2a1412451c829114545e601587b3105945de87a80448cbb18cc32e51758c8208828afc64b0441085631c8214a26300cc0224e759cea44c2894c20903211f5604e87d50cb91f8631887e0a22f2184419511585da09023f5c8350fd51ffe3ff87eca20b16040cb51039dbe3a7c76790eb1ba943d6016802f02f51eee3dd87eaa1db057444150d78136196c3eac7d5114543462bc915ea19b18fc33550c986d21332857cde51e8a07ec75550ab81721a3c12050a78026034284dc7350aea1cda10dc3190435424e0c59128a11744140dc506d8b06432282ac3352115408e2b890549fd30c5c88b48d18632440a467c18d21a123362ba9092919715d484d48c987c63fa245fc3f521e922f638990ae91730c4488a48b78616435a459c33521d922b62f890cc91431ebc338487b82ca41b243cc023214d21be3d290aa86470c2c19141df8316077a0eec18b03b90ef619c83bc86bf0cdc1af4365866e0d920d1c189034506860c481a0834b06240d24215862208521dcc339077108ce0c68232863f0c2c18f431d86160c721a6c335069920ae011902286930cd41a44351866a0d42228c33b08a10d8619b836086c70cdc1b14367866e0d9a226c33b0899115619d8454889f0cec22744ed8a7a13b2200c54108011f9e41587e6905320ac4144805905620123eac82b0fa9057643d815c8fc721ec3f1485190f6214240ec87b10dd1f4e43d87d2801f207400747cb903a1f2a3ddc8790f7521de43c88768f9321e43e4489f9142227a406c8b3101922a645f88bc90db22fc4364817917e205a440c8cb11011efe46587be909f232c427481591962052407c8cb101d226644c88a890eb226443a4869913221a2439c8ad10e5215e4568856908f22b442347c5915a1f12432c8b910c9215645c885490fb22dc43e47b3916e1eca42dc8b710b51dd64688774910b23343ba4883919e1dd2440c8c90ee91556440855490ff21fc2aa487d90fa15523f6c8850aa91fae441855482bb1fac0ae47e98fd205723f3c7ed02b91efe3f3815c801f1efc00747bb8f76003a3d9c7b3001d45ce253917085570c3415542ad861a0ab2275c53d09d50ede19c83b687770ce41dd43b586720ed2229c33b08a53a062468e80a2a70cf48a9514f8a86453a834c54320d1446e189911aa1f3151487c511d862a4472893c343224d43ce2f890f2a1870d0486150c78d1e431a85cc341217141ee19a907aa1630c348584ffb86823fea852c337214942de2a190b6a0d70c64835503f8a5640fa10fc319043d089618c8224883b151c20e435986820d621abc33d06ad13fe2a184fe86ab0cf41aa5171867a0d621a9c33d06a50f3e1a083ce87930d041e443c786820f1a20bc547082d10562a384148837151c20d4277862e09da13cc31704f1119e1a1846685870c5416142bd862a0af215dc315057511be1a1846e88d30d0c234437d867e0df2267c545099d13362a284cc899715142654273862e09ca13ac31704e9282e18a8a0a86ff0cfc1bf437b867e0dea1bbc33f06ed0de619f837887970d041e543cd86820f32236c34308d9131e2a284c689931514264432b86260caa196c31306590ca618983288a0f150c28345038a86140a280c5430a0114162a18504a06b0d0481a514d867e45328a2c29b228944b62c3912ca2470d0c891516f8b16065a86dc18521b541ce2a29072a1030c5c840516d8c8219ca8b5c1790f290cc6189818701e20cc28b4c023069d1f6e43c87db0189459e2b086be8fef)) (q (ReplayFast.packedGroup 6 0x15142a38ba3084a2e1a865c70f219642c29abc5450a8e2e8c5e2842b13294d568e38734a6a702bc23753519132222a9a5c5450a864d2a9a7c471092e120460d8c0b269b1a0c891534b815e11a29a4c343218d4d1e2c38196a68b050429953438416465a9a0c20b24014cfe2a18547267b17dc1e3533b87024ce60198378a66f1c8408782c0a3931e7438591c8a5e717b48ebc57725e5213e8eb884ea66b061c15090c0a32700f48c95333886e106a998c7ab0e051c163d38704852f0a5c13b532fa41616fa996c3930ae64cae37781c10b81068601581a0a527193c94952e780960f849735329854e0902993c59f06f54c963c4866aa63b1114284931ca6470abc0f953218dd2136298fc71509fd4c7627f84e707c22df298dc5f90c554c662fb83caa62f1a8c30585baa62b1ba42dd53138c060f32988c3ef0caa1852987c04b07c601ba986c52f020a14e2985c52f0a724c260828506a59717b432a92caa5fb012c2f692fca60f095c83f81171156439483a53058bde07ec4e3530384ca06ea980c7170eb94bfe95d844ea5fb0f8c1dc52fb84ca08fa97cc0dd09914bde1c292c787ea0d32925c6e324954afe2ac855708060dec00883caa50b00cc1bf504b809617b41f1904b077149ee2779126a3f7028c0624dc585ae1aaa6a6c01700f134260bf91fa991f029c33e845299031d4c63ec5830d8930661ed85ed0c2d08ce005823297f317dc3174bf3859a28ea553c583250929de3d0832291f71f7406246a5906a41ea0cfd2bf19c20c5418b823d0ab6067c8788bea833f4bbc95f8c19062e0c5411e8565063208ec00b81f517e6308433b80a10c0e2fe494c87870efe1d740cf8c81191e353463e419f84aa17bc0cf872d194d067e6288189062e0c641898a77157e2a9c47d819f050a21f445286a497e74bbc6108315062e08ec11e855b014249ec60c92bf17f24a646568bf321e234246604bf383a62fca684c6070f0e1dfc3ae8d4d03a634226a6c49700460c5418982570e5a41fc55a8abf11560b2c9634c1998323362674c20103d930669478bea97f330642bc857517f24a3c6a64c19862a0c5c6748577252230649478dc4a5eb004403c52f386a2422430a526f84f649ba6cec48d09023672935c57b24d54bc6050913aa0ff120c33c907e99d3089c67452ef862a0c5c91552ed8dd61aa2975c01700ed4ba62f788caa5cf139c1dd52e38b2a195497152e580e2145483252e3871616fa3e4c7fd0f924a32970c6830ad549ae33385de98a349ac62852df8dd649f2935c1c924d54b762af8626a5b70a0c58252d98bee3fea96bc5830ea61af296ac1130a71200624b8800a5a71bac57552d18aca1afa6a9c683015e128c88c4ce9862a0c5c6a9929119d14b3e024806ea59b180c02f81f4a5970f5430a5213a4261702964c5ef10f94b1e87280c6a58b17c41dc52c3838e065a960c55f07954afe18a831725214a762b8824f25394af61b284512577218441f52b98ae2170444588990d4614445e6529d8cf64a7295bc42116ae10944bd52b58f0e05b424f84a50a054ace2eb86faa56317dc85c52af87320d4a956c01100ed4aae2bf9172a553100c83152a78b2a0d7a952c4ef21714a8e019837ca54301342f883baa53f012c038529d8dd2123c354529b8b1212948b85299862a0c5c94bc0b90d1e090a94ac5f70c4d4a4e392862683db0c5418c81ec8fb719ec05187db050e03148ab86a8a5231a1411e528f8b0e08340cc528d809201c2945c05500ed4a2639286c4a50f04fc06852858d061d4c36252838dd22baa0f6c05303d94a062c48352a4ff1dfc3c68702a4fb0e1c2ca9106901319f405384508fb708c43ed8808a4f70c5418b823d24f3156c0cb526da4da0a9293bc3a506ad49d62c49170a4e719ec35452718d06449a937c17302ca03d2936c77f0f1a1bea935c317063206da934c2dd116d499e186870d110146b60c091aca4cb1eac2ec866ca3bf1a348ef47378e1a1cda90bc01d2296485a931c06902fa048a930c6b30d76440292fc1690a0d49763bc87890cd9496e0c38328a4b30e4c8835257821e1c8428152558f4a1adc37f5253a30e0c8a928c0f90e1a0aaa927c2f52225409e17c832e9f471dec8138222853f0a7c7d151bf844646fc3bd8a0aa49b204440c50cb902e22127d1c7ad21812f4e07284cc94cf2f4c8658a6697a7432c5e98611171d3e867d18fa10dda40827d1c6e90dde3e8a32ec5b50cb9492e07384cea00303fc0a24fcf9c6623247e783f52001492605b80b302f5491e22f853494df183c3058a6ea48b115c26352438296444408081f2a027404c7f05241933610945d6523f862a040c0bd523d82060b0291dcbd12473266c2158baca46f192c048841aa4470354911520da41a0d328f6c2f723d942fe85f899aa46b040c88e50bf97a210c45c845e98d0a1b0a109c70f0425179e2f385570bd11f4e0be87d30fc642fa0d8c08d0362088a919c0cd003948c622b84caa45f015403c522d8b061afa401c64b1005486690c812093bf277c28e8b90a0ef1e0483b8274a16308a4858522b815a08ea914c0e70999489e8a58222a44b0d0c1a0850090070244111421383b6084c40182aca4471b4413152218832443c8af521f8a0a48760b587f2964f1c343858b268fc302743f08120a4230a4486087790ef6484290dd1a50245) (ReplayFast.packedGroup 6 0x1df43c58c410df61ba45c843b3871a4e04618435d88920d741d9894d171a0f843be878b0df62e425c6c44919ae03c4585cb0b0dd61ba468a4b0b9b721bbc68d494d99ae361c585894d0dd235ea585c77d0f161bea4a6ccd71af64ddc6bb894d16162dac1c693811ab12c2e2a283971ab212e45e3494d9aea0fb45c8444b8a8a151c2cb859518ba453469a43b386ba112466b877d0a8a1e2c2a386fb089634e46aa8d45090e1ba45c68c5d129a139c1d98d4107020e345d28d350ac20dda4a6cc5d02ea15143c58543176a253425690c719da09e40788b0b04c234321d9c59703121ba42b8833909ce35045d283b30cee156c62c4b8d9aaa351437484870ae20ce42a285430a8e453469a8595071a2dac5c684e71a820d0c8638ba519da0ecc33b855b031a316643f87b716fa17025c6c1750a8a1e2c2a18bb5129a12b48638ba50ac203c402182752249112e3c584490efa1bec1ae8cd718b2112c37586e901e23452225c0210ae62e349b1882f0f6e24942254c6b8a8a151c633914d1ac9316666b8c590b2e16545bd4c5999ae36e40108573171a4d8c41787b70f161df437d844b0dde03c468d4b8d892212146dc49258ae6153c2cb859516f62e342488924971b00842a28547269611c49b1883311321a8c395872f171a453468f93411add2e36637934118b12dee2a2854718e245346b8444b87e600842b983350a8a150c2258d871b7212149b1882d10722dec6358343218e341c0c6887d171a0ece2a383b3175931ae2a184ad1b5a139c5da4ba58a8a150c9a94b7b8a8a150c2a8867725ce4d4c6d6444b804215cc2489363106622642258925895a2ee2225c4910ae615142a180af08de19dc2ad86a30e561cbc0cb8199037e4964695820b1b6d0d762248cd70a8a150c6bf8dc10ae21ef41ae8471089624946a483dd06a220bc3db8b7b1b4a02bc6d8846f0dd249645ccc55b16fb06fc0cb4b7b9afe11241ae909f124b335c6e0877d0f164ddc6d286fb1b621ba463c85450a86151c3fecbc3174a0eb45c4444b88e21ef40008005004235249bb93811b4a36c46b4867909720e3495e435d9b8235fc9a58da506ba00846a4858d06a60e8c4928db086bb37049a58da50cf2335c2b88d7f00962e643fe91531a9211fc1ee85450a86151c5bd8b7d16e20d4422583b306ba20b25ccd34b1b4a36fc1f18dc119ae1df43c586fb1b6211dc3748b82924b11dc5cc47fd8316325c2c3820303311ef62a285470b2e1654635914d1ad111263de87fd1096323c67984491a910d7641c833906ba0ee2224c3dd0042335c2b9934d1b4a012c19c85450a86151c67f8b7b16fa2dc449283510892112c1d9882d06bb1ecc43e802506ba4e8a67fd34d1b4a11d46d84cf3991e1e146798cff25ca364a98ec5430a1e2e2a972d34d090a36826c9c3e116fd33fe23d931c99e70f849a6854327263502647d34d1aee35fc69c847b07e62dfa5cccd930a8a151c9c08b991ad131e625c93811ad11ff661a8c45269a30f427383e10a862e2a3decc2508e2018c66b817902de12ac251939900c231e467f939503f617bc647939f054e271c87587fd1a8234e46a487bd25cd323e2f7856f0092062c25184ab08e233441fb8c8f1aee34e4679867d00420d44416883710b64e9a647d2e51a82139c973884910c2323c67652e587ee00841a8882d106e20c441c87cb11224b9267fccd708e212ac251939918f201240c5939d1b6236946bf8d49067617c42b9802107ba0d44416883710b64e6c9cf8cff014e19f4228800f10fa12e401293a38b1e1be46b4539d99ae11c425584a3273231e4024818b00c605bc0bc80610f0a4e8c6bb8d7b1a7215cc01083f306a220b441b885b274a15449d3939d19e54e9e2518d77067635ec23880a708a2003c25c80251ab20cfc91953a590b60cec024818b27364e7c67980a70cfa1144007887d097200942c786f91ab14e6e3c2816f27354e8e3c2816f0be24e8c6a084e725ce21244308c8f273a33b29d1c5f107c215cc0108351105a20e49738cc4a7430aa4879539f8d0a3226056824098f31e140b78c851912324464b857300420f74273937b105a20dc418883910b61f2c4488c8f25ca31e464d939d8d0a02b4120939ba6820b029ccc4a3095611c42a19391272a4e646a08d391a92139c4648b8aa733334419a88bf1062224441b87cb105a20e41fa802119ae15bc65c92e5809617b41dd92e5272f07dc88452e580964b929cac5431b0a36fc6d58d5107ba4e4e2738b8aa723080c884538f83a6065a9c6d28d241e22ca9c5c5430a8e430a5ccc4b907f62e621b1c02b0b320d8a9c4c67922ae41d214bc1c9052d4e1e1049108a70b00cc37c5123a246156c8b85383893e4d329c0c5450a8e4e02841d08310654e06019839906f14dfe3a98543095214ba9bec58522e54dee1ee8350a6f30e8c1ab537789424d2a9bac20b03314ba60fd92e8a6e715142a1854707920f1c00b93718aca11ba47dc8fb106d4dbe116887ca6db1c9435f50ed841e442225fc5430a8e017c30183ce897b1d5c29943ff8d0a09021fec4bf097a0ffc1fe90eca67715142a3933aa6d7150c2a383c70ab245c29b4c2af06054d9e2a2854326914d962a285430a8e0ddc1bc855f00220f3a9b1c3f306a14d860629157a2ae1aaa9afc4db26bb2194417535b8b0a0d5a9acc545132a))) (q (q (ReplayFast.packedGroup 6 0x1df429d878b0a86062c02481fb0bde1c9c633930500de4154946861510fa1bec18682a7164e03e416b817d0ca2194c2c981210fca1dd225ec729191e15bc25f85510cee12f401083f507260d34416905d100a19e433e87271a0e32740569329260920162b7802107ea12fc648804903f61e4e82a8725112d1ca664787291b4212fc33c87271b7112f6647878502de350433c867d1aaa33b425e82c1273d1ca66a284bf192a0cd4647856f097e062c2f78da10e4e36e423f88bf105a21f42cb859518d51c9e0318d6889d317bc0fd804907ea008463843cf9616335c25f8895079e32546428021192e0fdc2b785450a8e0e4c242834d106620bc44c87b709d2154c64e916f037e164493e8597190e453462745538e561a8a274cc850042325c1fb856f0a9e19dc2c88ba5037e32448b7867919c90f3e44a8b0b19ae15bc0c583cf0aa6153c33b8ba518de33948b781bf0e4e35146a084e9110e17041c0838d26ca34d2393c677174a153c2b7802107ea16446d0867d19f64e7c6d8847b054e43aa2c8c39324b2482c1a643cf912a2c2c66b856f0f0a1df43c583cf0eb61bec2c88727124a1ef2393c3350bde062c2aa887d1b8236c4416848b117d16462f781fb031615bc2258d491aaa0fdc395895921290f3e2f7818b0ade45bc0df83cf174a16446a0844b197e0cec2749365110e0e042e045918bde07ec024856f0a7600841fa8d150b22164c2cb85950f7a31ac1c98485069a4154875882d106e1ca4393830d20ba1f2c3ba81dd259e201445c43cf837e17bc0c5856f097e1e4c3c7817902ea1e2c2a185470ac215943418685079e004437c8cbf1a2a165c2ca8c9a9a2b0cd42f7818b0ade21fc2aa87b724b236c265fcd410896351469a833b10fe0e344444c9b98be0884845455587ea008419a85ef03f6062c2aa887d212a1f14416928d0a3622fa637c5ef031615bc64d833518de1ef46d2847f0cf21fac45f4c9b8bde07ec0c5856f1a82112c64d8d48912b2c2c44a4c9b86760fdc3958679212921462f781fb00920fd4010856f0a76150c2a3905518ce0d3439487270d9620b441b883120ba1f2c448930503ba4a3496793110c2a0c3428a80830ca22e9c42891e2912b12fc66b88950dd232546a28db118df0cd424892e9211222fa44ac4bf19ae225464a8d451b7207ec01083f518de0e041c393651ac931be2f786e70ade415463387250cee439a44ac6e719ae15bc25f8895192e35246e081fb0bde00841fa83930b164154637936c912b335c37784bf19ca45bc44a81d318f522568b78c9b221207dc2c583f719ae1b9c2b7818b0bde31bc5d286c30d7e11c43928617111e225441a83491a82112c19d84e89937335c3778381071a0e4c9b281d31ef131be33b8cb100420e4c633c5ef031615bc19a834d105a20c443e88910b621852585ccd70efa1e2c2c68c6f26d6129c37d8c671b820fdc5c8938f1615319e3c58c6f0efa4dac37d8785094e1d6c25f8cd718ce325c64a83f70e561ba45cb4c6798de4dac253858d26ee335c64d86e918ce368264dc78b18de1df437d858d0f1e19b49bc8547247632fa633c679067617bc0fd818b0ade1ba45858db125860fdc3958c670b2e4252637c4ab26d5271e1ae8cd718964dcc6d589c70ae635646a849c799ae0d7462593731b5612fc64d8d1518de018c2a18547078e17ac2ac8d591aa200844e3882d069a0d3c1f9847f1b7e371c6b4c4bd21d9271e0c589c703ee06626acc5430a8e0f2400883c70abe1be46b7855919ae3454637877d0a8a1e2c9b5884b22e611c46e38dbf21d236dc37d8679037e1ba425c92b9170d34ae00b80d098df15142a385970b2a31ba4e3c33b20ba21f44e3867d0cf20a9c682939f1b8d34561c093651ade0e346db47e1a6760e1c61844e98bde417443e93050cfa19e41538ced273e35521aec35d184a13a43f0802119611f862538d1a89d313a466e87e118f307dc90047e186ba30949be87e11962323c66b85711972331402583dd0cf211fc9a08351195620b441b883320ba1f2c44c80712402080c63b90f305a2371244bc5430a5e14d4238811306a2483c03847e189d230941ae8cdd26fe3392274cc2506ba335c27487e1095233923f0c56f1972339488481f71a3634546588c79199913a61ae8c2509d21f8444b8cb89a3716348b8489799ae15bc2a185ed07c6346c3e588970c2e434c39293451955346e1f1804b0a8601c408985309a2b0f8c2f6804b18e3150c41b88310f9634523f0c4e9184a0d742a181fd1956050429844e98d26335c2b7835d184a323c23884a70fc213a40fb8cb1197233346628c710dd20e4c33c8833105e064444c87b7037e1a8c30685c48fc317b465c44e999720d7461284a708e2335c647850919620f8c02586930ade31c4979882d106e20c432a88390f96224466292fd07764c3c03890d309d202140be87e09a2b224403886170a67044c39285329a1b151c21f4cf38ae633ca637cd6f229a31ba25ec1410a8612a425e4cff8bf207ca679c34d07260e446c74c8f893a4d2a638cc7118f30f741c9834c98e335146bd8db91b4211fc9bd4c59a41e0d3261ac18d10fa19f433d8c3d0936313260ec3a3129b151c21d4449971a12946268c410cf21ba4909435d88920d74622894d18692e362a285470b2e165460e914d186125361f08c4d19ae) (ReplayFast.packedGroup 6 0x4292095c05102550ad615a81f2a66b49f43fc88be94870a041458a42a667192c21f501b8dd6406a993c14300f94b4e3bd87890df540163f5907a94a30e7c01993269493094c9694a47948e0b741638a48948f291c1698a509c6f3fc480283dd1c6d01ee160923d021601ea996c4051ff520061278800a65300cc1bd531d816a08fa988d32f06994c3e0518c6e915f22bc379530781fe02ea97bc483271116462b985908fb709543ed509383f6424a82ac57720a94bb62b892ec8aa715d42a947bd80461ef2979c02125ed41fe12b907ea5e315d498352e78ade4c42972c3db25e5233e12788cea13f15dc84f52e380424dea635c57318d51c1618a8704a597165c99652c980424d8a961c56f25c530662bb8c18a57b15bc9654fa3811a3e8a93ec1fb24f92a9e24d8aa69b7f1ebc86040e381c636fa8c5c2df2315321e2388c86a573146498e52718c7e4cca928c2d724a146660bf9198917f0cd445f48ad831622b21d9c0bd076546ae2519270a07f150c81f48b7884a02140c091ab116d4a26181830902060b0a93ec0490bde077293bc4ef079949660a080d0a45302a406852138116105a907c4ab0b124aba8f1c6e3245146be2cd859d0f2946362bf9276a29b15fc1ab5027830a409a876c52921d9098e3678262a247014c0278220a1db115c84550c7802e04e403b509f87b60d2284ac1d720cd422e0828502a0cb00ec1bc4f7982d205840a34dc58b460dea6e0c03702f51086210898308522dda219c433133210b44c14433886610bc5c74dbf835a09da6d8c1d7220936968ef82409b2721cc42f4d7f8a7e2f1a6b4c2c7059626c212dc22904b53566301805f0a560f326a4c6430ad5347e3c187f29a2b017427b83cc997f014c0f94c9d8ef61e0c3ad4c9b8f4a1bea64bc7ad26690cb60c2832c992303dc0b5918c990f11e4247848d1aaa4d346a04c8587aa0fec5bc4c7f9b6212648914c719b0e12fc64e4c6f8cf608c2635c38722d1319e2a289d898c7081c03c4c5f852603d262ec9c718a5315e2a285430d0611ba62ac1c90089313e28a89d8988b00041a74c358846288a60fcc1f186a31146aa848f1a89311624b848d1b7130d661a8c1f08e24d346a0848d1b4130d660f848108f2351260fc58d178711c48b84ba585ee1d7a5c6c0ad01a12dee65a85470a8a45346294b2784aa4b4a402c05300ed1ef6240937a889716bc2c793850e4e165c2ca844b0b1e317c0e48197138e156c5bd825504ae093c5d288050f79271e0e4916e900b1e3c0bc8c5f1a3e099411f823d00260abc11081bc8f7b15142a38c1e889716542cb8c6b0b2e16542258b2716f5112e3de85950b2e15242a28543138e2f0c402934d093e1a0c5c6844b08de0e4c97849c7938e30d42ca85972702317c0e690e8938f112c1c987bd186a271c2a480a5227530f609f85308f7b16542cb84710f7a2dec9a68c3d178611d422547bd8b2a165c23b8487091e2f0c3de8c8f184930f623885950b2e4d345e1847325361ef261ac5af18631c9c613c17502ce02f407a4c1f99e2453462a4bc38a8a151c631914d1ac12c9e34985950b2e1df43c585af164d2e962a285471a1e453462b4b278df64a0c6354b0b839a44924e3c0f1184925662b2855b0c5d249602981f0917304f406848978a8a151c99c485189722f0a402c4a326951f96132823c8e4f30941d9c727251e0ecc393813f0f0a1df42a185310a6a12a43ae87e1841201f23c9c8870b751c9e1ae8bee8893062c2b792c887670d743c2877d076611243ad87610b1643c45f74449984a0ecc1ae844917de1c9c3be8209027a44a48d383088e4f3374655873119a113a605691af033112f611f82c288930ecc1ae8cd7089207dc2a1854717de33746688209040215bc6558c77097a430c65c44bd8bde0f7c832804d111e417441c90f307760aa42738ca126ce3312224c77d19ae1e2c88483cf0dfa339465286eb17a90f3e0e9819087670d749478bee86bb0d7499f83cf18820f3c4e3835d19ae1e143be878b097a313437d86e9076631143ad83f70e562e5a1d9cc4d097e307c2f7818b171a15bc1a084e90e4e12641d98c3d06761124394c1bf21d11c9e23885450a8630b42598335117e431c4168c35184d13a625f8c1f0ade4dac61680210fc213a4245834e897b0d7425f83cf183e335c4e3856f097a155461e872726d630b401087e108ea13a41a74727897e307c2f781fb009215bc2528c2d00420fd43f087928aab126c9a644bd879e162c4e3835d097e307c66b8b8d0ade0eac62283f7097a30f49a6849f185a00843f0885116fa164225ec9c7079e31141fb858b19ae1e3c3be8445097a12bc2aa866b187219545c745558a8a0d5c1cb8c3109722e1a25ec9c707ee0f3c2c5835d097e307c2f781fb19ae2e342b7936b185a00843f0855520aa19dc94443cf99ae271c2b7835d097e150c2a38b0b079e323c39484bd0e4e32142258d41031607ec2f7833b10fe424c41d821107920f1c008855f0df234d41c684b9214a31740e481b88e4f335c1ae89c716160f3c25e8729191e12fc3f2872708ea3242393c4bf0e4e201464e48958c1216ea402c56f00420fd41c9834d1066226425f85430dd21a8c396872518fe050429a47e599ae271c2b7802107ea0d7458583cf0e520e4c1a68831112220dc3e5882d20ba0cd425e8509097e)) (q (ReplayFast.packedGroup 6 0x3e547ce847f1f0151f613b91410dba3222a3dc29b1fd151e636b86faa8ef1b5ca3ac369219205c420d54738bae4cc2929d253013951c635b8c9aa8df0f0420e546d873a44c2a35c49f22e151a636b84cca8cf15e443c867b22ad4e361fa938ca89b3cf47a184851e0d16ce2d98a10a877169c3ca4a2ba35e177a350ca2b0d41407e0e990e8a023032c18c914b02f604048e14a35803a452c01882228d432bac51486a11469196e0c0865a96270b4c16e8b12a007400c80f84e7202150d6929809a88cf1a0c2335433a89a50d4a19519ba336027a04bc181012e461c18f53eb8ac24faa5f9d43b1e023d0c24b8e4e9473011401680330835289e51c8bf3148116ce51485b3144d3cc67988f0309023942a32c5ff078d518e2968762a3a30bec8e854618f061ddc336545f8f061ddc064866ca8bb17242e890ba8ba71ddc3c086fa8b97036c13c40c98b96174c85d40c381920014061545b85421b0aa2cc16320d5501e08c811d1c81388e19f8e22a7fb4ff4a034f0f9e7e3c3c1c38f009f233df41c98f90a5e715dc979507f8aea41fa978c01f25e1116636d8458a7a7197c9e953c58db64f129e6c71927994ec638a93b0a78f1b6c9e353898dc64e229a9c5ab26a54cb62fd932ca46b0bdc91a43fd8a820ff2768cedd1d9e0e1c768542fa85e2daa451cf1111465164143828f15e1516657e82831661515e2048dc48b37197c2cd54559dbe3b3c1fa8dd49c47168c2b54e0d9c4638341f383ef07aa38026f9d4551be60f9c1f78dee9be737cc1fa8f7ca8ab3e4c7c383e91bf1514e8448348a8a30f547bd4fff9fc238ac1ee8ffea89f508c37686ef1e8d50bea178b5ca89b50cc245848d1ca93f463fb88229c3b17ec1e34e0d9c1a0f5c1f48fd09c1b38341e88e1ca2bb1ba48ae544b8af618aa2d2c0310b49512628f944790e620c2a22c3d91c29510e2898bb2a883017427d8110a2bb15e4011849722ba1ab2a1fc3ed07e63beaa1eca2f186b30d450e543ba87639542488e42a87712542498f0693ef0a144fb47ff8be21ffc45651898932346a451ca03142e0a144f9465b8cb646222dcca0913f20a1451845b78b7216dc5de465b9146196a962c04d2589453e8a79318a8731e443c7924922311eee01587baa86f0294240913a8b4b16940dc54359e7a125c72654339e0e3bfc2478e42a86319e4355459b8b3615ec2f1542f89a62d92a16c5ed1d4950ae011849721a1505e34794169e2350aca168f11070a3c0aa16c38d07263bdaa15cf0d1dfe0e1c79c542987aa0f9c77c5425a852509478183831e2150a677d8f09070e3ca2a13c7a30645196e3d1865aa84b0e2c1c88ef6a8473b6479c86eb1e79500e05c84b29657078408182f30581278e08494029377278c16682e31375278e4f182cb16554c7622e8538a067168c819521185824c7415e4fcfa78e4842719c16902e2018406c42638bf610141e3415584c6055415548c98a4e1d6a442ce331f9e23241fb83f31fa1205e1148885102e4942a10c02b0345507e1148b22a8231e84a084a8d810a020c5464a45884a2eaa3b6c76d148950763c1877b041a08243ae541b8c4a15aaa0cc36923c5505e05c846ca73700ac9cd50dd85f64372a0ac01900ed42ce3c1877b21654f3e3c493cf1a91504e34190e6a7771e0c3c493baa8231e645a64b0f85a22c3aa07c5830c4d50360f38060a7671e8c18f43ff87fe4ecaa05c275039a09e2a04c7a1063d501e4e18b1505ae2d324efc9df17a950162d1837e9cf30f7473c54038a0e141422f8538a8030ba45a753ff802e0902326c5570c9939a67bb8e69049e3d2a5e9c87b17a54ff66b48b2913720ba455853e38d0a4f8a9fdd3f712a54fe61458afca7ef251426a891ea7a715ec9e9464d8ab219329fac51d0a2a2e2a9f9c2db05ba278a9f8c2c30609246e2fd83ca91b3246c46c82db11e14fbe34290e6a7db0144027817aa7d700dc1bd53e98b464ca29f3c24104f14f961a1833d09594f8e14884b2a7c31a4c12e53cd8a524f329efd28507511a462308690a7bb15842b2864ca7b7149c85b445988b2132a9ecc15f065d469628d91a4a7af102426653d58bfa2492933d2670e1a0b5c45d8734a433494416b80f924314f4e2cd85dea7a317cc31553cf86d24f126a4c6471a914f3622e908aa42315ac43dc343067e131a148c3430d1e15aa0d3c2912422069c43d48e791ce15aa534ca6909aa298a9e5c2270d214f2634186c2a78f116487c53c588b2131a9e1c4d7167d4f061519330a77f024c0bd4a2b8d3e1a74515476d8eda44329dec3f71c0d2dbe02b81f096c72dbc5b1869f158d2b4e5cb869f15a54eee2838169099d469639a91a502414ee63508aeaa76f1a7434d89eaa76b0b8c4d453b3a15612ca9d8c52b2329432e29e90caa75f10ec33753ad80d2269a9d5c0170026024a9d4c0e704f1432e18790caa74f00cc20b53a587b2380a9d1c50509fe042488c539d8a162d22819c3690c9937c68198df91bde0f6c6f8539b8b320d9a9ccc3db11654e56087810708d94e260738276a6ff417493e537d89de0f1a0d0c59903414d3605a934c90db21b4410537b86f6023410e536da20e482c1a4536580020d329b1c0ed02f54d4e01e81b8a69b0ac412053458452098a527c77b0f121c0a522c7990d3a1bca521ca43148a09f452746978d2e1faa99dc7f11082) (ReplayFast.packedGroup 6 0x214c42c87b510ea2d6ca5c84871ac51e4e2b88daf0f26359a394c4e11116338c43392af2642215c3948b9a91170e2c1ca8d6290af0fac28f8d9f072a121ca6144e199c6219c95786550a8214fc270932111162e6c1f5851f1b3e0e543748487086a215c26c53218a7e350c69f83950dd211dca6884d8911713841db872910ab0e041ab472990ce19541db8ce30a82537c3948d9f1af245cc61f84832982217442d8855114a10d483f83ef1a5230340a1928a8e530edc6718729091e11dc8b98c3a8e53338c37488670caa15c4990886911161ca42e24b9b9b5e368c1ca847729ad138667188670caa332c1ca8541173610d442c886909c12e6e433865519960e54a6f8ce30dd24abc2b883b707d60fbca5e8d371a8e2fec9528565173621a44458b7d0b8952f61db94bca56312648b852af8caa15c41c883e729a6537ca6a885310aa1ed44178b5b20f60d2486a847f004230346bc834100aa358c61f8d9f015e00cc00e4cef90865392001c5410a7a000a5adc38b254d21ce2438d4690cf0edca708b5b255e21cc8b88ce3076e219c24c8471297a530a433cccb19c611c41db83570732219c19e85410a7a107c990886310ca1ed4a7488a7254e12845ff8c2f253a33bc05c868f29de539c22b92b116ea0f4c6ab54ef9a92105420d805529db023c00e54e78a8214fc5d14873a9c22d6c95783b719c60d5c8b8839908e221cca7388670932530ea7488632642358ca618d9ea9d31ed442d92a72982357a433cd6710ce36baa73c53d0a120fb42589499971614fc22b8b8690e70edc8b8847106ae0e6467191730942535c1f6949929ce21cca608d5f1b3e219e95394ab2641215e42b8866a9cf17d42fb84fea9af36bc6d1932129a352c4a6054cf8bee15aaa61d2a725765302957cdb5255e36f45ad94e1076e338c29f86e9090e136443187b5254e35b4a5ec39906ad4abe5ad94e1076e338c29f9173189236d4374848f09b2218c3da885b254e52f49578d6c96b753846718571195e2d6ca6183e9299d530ea708caf16b6338ca61847f2982217443284e11b69530e2b894c31b060f44a67d4d51b69530e2b894d7075636a42b88dbd298613bc2b294cb1892008ca688db496b7338ca7494cf07d20f9410694e7196e107c6088b5b181211fca60885d10ca4c846064b5b8ae216bc2778c0d091653445ad8023093a2f92a67cce30ae2533aa73c20d0ae20f44a7394eb80425294421834ca9d30edc0cc54e7a9aa3032a72c5410a7a01342f883bca9c7150429e853f17820da45d354e1876e0e041c8839506ae350a976c25525d952761da949d297133e6a0b8cf8a9bf15041ea83b5086a215442254dd8a8214fc5d18d7f0c7e536e3d5866a876f16341db54d98f6a4a9c6b144e18dd214fc27053218a7e4c823c9c595254e1ba43da8792a97b11c424c94c11b512e6e29f86e909b211c42478477185649ec69f43b7995e338ca5e856d17360edc2c394d929af0f9424894d529ae0d22a6cc56d1b7a0f9ca6a8daea9af20bc42a8db529a715041f386550869534629f848b0dd2534c1a754cfa9aa332a1dbcb9b19c652f42b68541076e0fa401094d5069a20bc42a84350caa161c6da43b79736338ca5e856d299e0edc23f94c52982008c430883306920f9c1e885871892360ca64c13f25150ede2c394c8800720f43da8847105a0edc001834ca993338ca5e8b9b299e14242ac94c907ce0f44a6154c98ada1504a6a94c929a241eaa6ac53f09161ba41a494d3a6ba1362a64c56d0a8253241a494d1905e2154a6854c98a825324a68c4350caa36d2a64c55b0ab215b42a0853d10a6215441c882f069a000c1db94c8a99f15b42a08587182a0f9c32a843510aa20bc1a494cd89163032a64d4c9299952962a0853d2949533661992a518752ebe24584911b5d2e6e2c08cd496b7150429e853f16b62e6c8ff8baea997127489354c988e2122c2488daf1b3e49ec6bc54c7893a49eaa5cc53d2971531623f834f222e5302a61cdbd182a360c9528da8a98314f429f8679089952f62c094bd297f0e441c78db2a97b16046c9cd4b072a350a28fc53d0a7e19e423e851f1b26113228fc53d0e5611f428f54bb88ee350aa5bc53d0a7e11fc33c94b7116552e6395851ea96f445c22654b58f6a0d82a59c53f08f2136ca5094b190b6218aa57d2a7295b1384a55c869107d52a62c68356876b150429e85ed0769529e2388354a54f150429f92a6a94b012c1db54a3804612041a591172941148608c8520a94314f429f80a5089d527e1db949d907221c2a4dc0af0039526629e8b8aa5271b5c87c48738a8214f442e885f10aa21cc21a92930a3d525e33e8230a92b1ea419543bb8bda0eeaa49c1970aae46823ffc18b0ffd31560188c54a9234adc5a9548f8d5e1ad46a4548d862e1b643ca51b58c3646d2989c05f2625522601e9488a917173c2e3856aa04b40940de53ad80d64eb2a44c5ab06f5521636f84cc96c719048359485043d2b0e8ef823c928706ec136879492832d8c9dc8ac30d3a2d8247ac8f51286256c34f88fc91eb4ee44a0869d11e94ee634d93b8970b1a2c343879495972e14565869d1705521e0448220a90b02240f954838d0219fc3ca548187263cf2a3fc58b0d89506e38b82c2842b021c10a52538af6177a369c6d50da615aa7cec61d28353e560c092529f03)))) (q (q (q (ReplayFast.packedGroup 6 0x160c2be94dd178a117439082bf058648fc179809116dd475608286b5207e14ac6a9814921e2051a68bc3530a7e107c2c485830afa53745e28d011a9e31246988d53028236a423d8dbc9a03195466a445d8a7e2c8c5728b07047a08a468086551a05104e22e81710826345c29e8997179a4754a6f8b66a3ab1b5c8644d17882611740b8847106a614f420f86e71a2e2d9c1b4947523aa43229e7d1710751345e20994e89787160c2be866a882711740bb853b06a6104ca41841f26424f1420a83411a2e2f0ca804d1788ba104c99093cf083e4f1420a83bf0dbe0d4c68b94758b1215f41d452e186820d4c20f92e12a010d661a98daf07ca350c2c48358a79f104c20f845d26424f14a7a53cb96a625ec2188b68a78b1e0426094f6a64305dc0b8853b083e1e54990833f06e6103c1b48353083e1c642c1857d07aa19ac2198b52a643133c27c8414882711740b8878908261332970d2710b1241be5cd906e945f25942188a2e97c714ec5cd8be30f2a13d4837cd4707ce36f25f1cbdf07ce2f8a5cdc3e507d6353a230c64706e6106a1c5cb9b07220e2c699445d86a611743c4846110f71a0c87c44618f1221ec1a9858b1a91117622e83530a76107c3f9841b24260da41b984609b2752fc6c9446186a611c494084610c0e14f420f906f10b1449e5c5842d20de2f2a230c34106a611842388d4f1b6a123423a8c49224e36a2938c34108c3160ca67445d883e11843f9841b06d22f0c22e5213a9061a0c909445d883e106c1b987f3077e0d041a9853b1a2e15ac22e92138cfe05cc2654d1786824b825e1c353083e16242c1857d0cd626245e18d431a960e5432a8b6897870d4c2c48583131215f41f394bf16a526266a78db508ea12146d484ef1b79118634f8353083e1184341878910f6352234fc58b06a50f561a985830b120f546c183d11a9d11863c494f50996103468f445d8e321e543f986db29f110d6218898887ab0f541f38d36876f1dec3bc947486db15841b9950086a70d4c1b683b719c610d45e1839f27890ede20f869f19c64f3c5e1836d24be0d4c20a84170f1218fc0b890c929a10db65e1869f06a64f3c1db853f083e1174230833f06d20db41b58bb10e3212b425994f70a12149c29480bd1792276468b83c12465345e29f8153236e1fcc59187891a924f2c90c446188ba1a7c9e7853f083e53d45d884610782484a230c41f06a61a7c5e1853f29ea12cc5c3846124e22f82636c4311329118629f8945011e48ca22ec69f279e0edc29d853f083e0d0c63684611762117c22e8d49082a106c1e084fb02c605dc9034c6d86862f0c34f8353279e10d41db853f06d20dac5d8845d0ad60efc5c3839f26412f0e34f8353279e0edc29f841f067a2f0c6368d1706d20db45d8845f08ba00746a483c101161fca68bc33d0a7e11845d8845f08ba12646a4921508360f04a764c6d97861a7c1a9843519c6107c1c085410a7e0e641d292371b6635ac6d394c110ba20ec432835f214a13642c78c6d0dda46840e68d1688c31184a804bc3876e2f0a96cc1090039497e92f848b090e11dc6a384ef1a7d497e6a1847f0922367c2778dae975710c45d5469f8a8224d429f8ba306a64f3c21a83b724be1a7c5bb88bd073e352c99083e707d2370c96c8c128d3f338c1db8435279e0d4c92f8541173a4f14528869ea78b53bc6d9469f8a822e7429f8ba301ba338c29f8541174651a45d6869f15b1497e2a089350a7e2e8c1cc9171117b115c9e2924509921e0436f816901ca15ac1e2850686a70edc2a0835316ae22f41ab94fe917b15041a98b57117a0edca7848bda6520d4e9e783b719c614ec20f925f0686222c22b846106a62d746a4950109820dcc38c856b077e1fcc0bb879512f622f45b4843116a522f629d88bd0f562db434d8b6aaa03352420a841b077e05c4a42856aa9ff53fc6a183831ac553fe1c4838f1a6521ce4398d4286a7222c92f93cf08ae0edc1a994fd99960e3c65754fb8b3e4a8a92fd25f111553c62cf835729e1347e0b481711a3e141a92fd3cf083e53d4a7d87890f06103492f84caa9f7037420f94f506e60cfc9e783b709961e0436d94f70fe653e61df856aa9ef05ac2078506a79f150429e853f083e4f3c5e08ba729ea538ca70d4e116cd53d626484c702e21e2420d54f38a7a14fc5e0878921f153c621a8db3071e352aa77c48b1a954f3e29e93cf16ce53a629e94e0a79f14f42a08ba70a7e2f041a183b7083e538ca748bb308b64f3c20a841b00b253b2a74c53d083e338c5c594e9179610c44cb54e98a8214f45d3853f178218fca3b8bcd0d3e2b9aa70c99729bf10bc5c554d7882a105c3c494d582e2133aa69c16b0a0d534629f8bc5298b14fc4ca8431170d530e38a8506a42b105420b87832429487627f85010f0648728dbc10f236d52f669b83e51af9522e1e883d31a8d4c866c083d11a954ac69dd84148e331c6438e856aa55f1eaca45867297c326542188bc4973735ac1c18d4a96b715e4a62488b8a7e2e1c5b2842f1329219e29d859f0b4e2f843ca485996ce215e5c5842d1795210602e83cc8f271e2420684ce8e53182c6a744e18b3a1b6c2b5443599c6219c95786550ae20edc270888b29be1ca421a879310ae16549538841111a16ec37492b11a85215e6998d5710a712641ac4435911619542a083eb086a) (ReplayFast.packedGroup 6 0x14f429f8bc0865b0d6429e841f02121de43bd83530d0614fc5e0846106590d661a9868302121dec3bb87790a7e107c1c5836b24ae140c845816906da103426583591762276428c8da308f211d4621884b1a8d1036084877706a61a0c1b5850302d21de429f84cb170d0db61a986b30d0a1de429f845917922e1c4ec8ae5164614741748cfd1a5e08a41828b07064e09d21b5c10906a614243a5836b094a14a435893c70ede05640a9853f17922e1c4ec8ae5178e0ba488688c50fc6048c1f483ef00da34746a7820b14c50dae08483530e961ddc1b5836d0f561b02190d1c706410e2e20a94f70fe50db629f8bc517922ec4341855b0aca2e1c98686270c16141c4c48db51b52212c23c8c4886d704241a986830ef243e2196d4d5083504261a9841f065a0424341867f06d60db468f84ca86db0d4c341853b29e6484a1b5c35302121a0c196853b083e484c20694f482130cb41a9841f06da16242be841302120f548ff8b528213107c1a9836d0b0615f4866841302120dac19684ef29ea0da49e5436d883e0cb4084838b0a760db21c5c34306820cfc958436d9a920db4a8087190ad60efc3f98177278a1e52084c36b065a04241a9853d083e2ecc24d846129e90dae19683530a7a14ec20f836b0b8e0e2c1b48373081a2d9c9099271224d104e1a9858908250e2e1968353083e0e2c34194f48717107c29e836b12960cb40848bb30716352420d81710b8e0d4ca7a9485093e49c48378b8a87170d4c29e841f0b1215f41c583a916cd171e29e836b12960cb41a9841f0d76171ca6b84150d06352235dc53d07aa2e2a2e3c36b0a7a0cb4230c36929c10dae196810906a6107c1b5921d242a1a0c22b84c106d22d7423093210fe511861a986431c464a04209c57d1b250dae196810906a614ec1b5816b02ee1044207948326421e0436f850308ae4b845bf436b877e0cb41a9841f08c20dac3c087830d02106c1b4834106a615ac93885890afa2f8c209436b8a760d4c19685c7083e11841df834102121aec2b5858906d641bc5bf46bb8a760d4c19685c7083e118493845c78d06140c0b4816d0f26520a1b5c32d06a614ec20f84570a0605a40b687932906106c1b4836b0b0615f483784139b262d4a1b5c32d083e11841df83410ad50cb608483530a7a14ec29f841f178225145d88bd9065a2f2435987150d76352490f83bf0ad6104c20d836b0b4e219c5b2879507224ad45ef44138a7e25140848bb106a60cb45e486bb0d6614f45e0841f17b21c546a4921f077e15ac29d816b02ee103c28191af1116127c1d4432d8a7e0cb45ec81090a7e2ec429e8bc106a6107c20989d9128a18fc5e193cd020a2f7439286bf0b8e19ca5eec7190ad60efc2824413883e0d4c31f8bc30e4a2f6429f89450226104c5ee8be118521afc1828307114219cc2e391b4985314fc697851d170d2f8629f83530a7a2f04392863f0226104c20f8bc317b225148c790ad077e1b4c35f4bd9821214fc5d8853d1782149c2948bc913b22f645eec2e915c92f661a981090a7e2ec429e8bc10a4e14a44ec8b8717921424349876f02b21dac39a84f7918a1f8c9318994882714fc4ec8bc90a7a2f0429d867f29062b94856831305d20c145ee432d97c22e1a0b2c6810d06422a084c109065a1b9c23886c106a5042629e853f08262f0419686e708e20d4c29d841f0e2a2f640b2852b0ea62e1c27b83d502121fcc20a817729ee520c88c92eb22e23832084c53f0a7a2f045c383d50a5627641a9875308e21c544a2841f1a921a0c5728507017e042422e92871096383227bc53f0826107c1a9832d0dce11c45ec8165170e1d4c27b857d219a2f8227bc53d0a7e104c5e0841f06a60cb4373847117b2059427b8b870a5627643a987151852117442585e9057e2c8c57282d11a3a0f9c6984c298a7a14fc2098bc1083e0d4c19686e708e22f640b2852b13b202fc572445d86a631241f3929b1855059629e853f17821c544a284710a761d8422e8583077e2e1c0b289d90a3234bc614925716460b445724c2988e24f220b2c7150ec2160c082903f0d06354c2b58d490292058c0b2943b08352f6629f83530eae1d545c3927520dd11769d1868324390cb6209847106a61a4c3b7853d0a7605640a9876b0a7e2f044a28d7f065a276457280bf08ba0b148d28bc90e2a523c35786b50eae31b49d18d53077e2f646144c6d8e2a523c35786b50eae41a49d1816d077e30a60a7879488bb14fc209832d13b22b9405f8d7f0a7a2f0423883530a7611745ee8c291aa6339c0778c6c99cf14f429f8bc1160e40ec673822916461c860878721057d31b636c914501b61a14644810f236e42b4208817a97b70a84195445d85d20b6c5e48b470d5e1ad4a2d832a865b104c29f835308e214f45e08d7f030647545e4810515ca11745ed8c6d0d8a340416e8b4705420cb2636c53f0d0a1a048a282bf160e2c8c169822919cd2f6e23884130a7e0d4c29e8bc11afe060c8ea845d058a340436286810a7e104c6bf835308e214ec29e8bc1128a060c8ea845d058a34043628685228a2c1c5729309170e0efc0a78c6d178a18fca4190ad283e2f6a636c53f18d934061a9853f083e16242c1857d1a2e53745e28d0116df36a42408d4e88bb060c29e853f178204146bf83530a76107c341846b22321b148a280b30ab2)) (q (ReplayFast.packedGroup 6 0x34be7968f2509163bea103c5f9040e32fa54ec2871539347e3d391649a2f1ccc44e86588ceb036c33a42318cf609241184d018dc64ea267ec4ef282d1f263e4930499cf3d246f481fb1d5931b61698229216249349114c298b2e4caa1b2c3f506ca3afa4b3d3ad12cd17fe2ff84f50799173e2e786d297c74c4c8af83c897bb016420383c890ff13d4a32436587ee2f741b2887f06aa2f8c8c68e6497c70d5c253857f1ecd21fe1b28be317ba0fdc1aa8c2910fe129c1c68f64985315bc73184a50932399c7308e5f071a003243fc56f10960d5425384a11ed23d940068f6286cb2f8c5ee83ef07c60fdc1c083a31eba39747aa9173094e212c955856d0ab63d847af927b1eb23d6c006c4b90b2a0cdc37484770cf231b4006800906ca20fc3da883b1132221c43f88950d452f8e5ee83ef07c60fdc61483a307de0fdc1f18bdd17c630a66738cfd18523d746408e5c99fb39646408f5299cf3d5c72d8c81894e0d52614d2bf06ad2f76a5483a329520fbc5ee8be387323d425eecd1b08e20fbc5ee849917c652a46148c8107463d62640c381014a31b41d18f5a98db19e42ca857509721ba4228885d10b61edc4529316985346341d18f5e97c7346c5ee84a51d952f761fb83ef0b1a2f725f0c55926f12f7e87280c297bb4de47ae4bdb8db251ea5ecc18105be019c8cd4bd7a30e02625e6c29d24b5048e07c82d702452f0e3d68bda881b15642064bab809604741f08070974712449644b9b89de46aa47dc02311f52c262b2846c95a70bec1974acb84523d2a537c54523c929b617d91da94c709245754413830a104a0a8c4b524ee12ca04fc58326e9026604c8151013d262624484871ca9237e1ed905886571ebc19548bd85f6525245ac2d302a9222e9db89ee90f72b2c9dc8ad290cf029ca4b48598f12169413b48578bee0f322eac5cd0baa15aa267c781099d20a62ae856911be24bc493892d126224a42da869b0d7a400a407c5770ae615e4810480b88ea122c71447bb94de29b43088bd688a7114c7e045e18ac615742f047b38ace157431347938abe15642ef4771a3e20512379d1430cd91aee2018a508d73007c08b80708d67067474346b18bde185a08dd4071b92046c6eb42318b2e09840e085c1110e1fbc40381a3001208c234fc203232d19260c580490f65171e333862c89ef06243dd445d8b1a4de222cc3a70875114e7fb847f1fe90f5633c845282ab0a04114870d0d3a05544058258878b0a7484643b78f5e19b20aac80f102a05521b8c6b90d6215aa1a9c3190c921e520b2c59f06ed042608483d514a204242a0853d174e14fc5d183b70dae470429f854102122e8c1db86d706a621ec2a081090a7e2e8c1db86d70a7a2e9c0b290f908c6034429f854102122e8c29e8ba708b20edc36b90f908c60f541b7869f126a15ac38c837108c200741e285050a8204245ce816513a60d4c56c8c81017e11745bb43b78a7e15040848ba30d3e0d4c27b83b702d21b0c341867f09950ede27b869f06a64f2422c83d5073214fc2a0810917462e7434f853d174e24d41b7871902ca0d4c281850721f219fc2b592d7078a26245bb8077076d13de34f81090a8214f45d389350a7e2e8c1ea845906de1c641b88353083e115c9e390f90ef21e244c584610a0e49c45bb866b1755118608692d888b315040848b5729fa1a7c1ab43d58212150429f8ba306a60f54341867f098d0f5608485410d3e24d429f8ba30a7a2e9c1a988bd01ba51a4361416582ca15841ea416582ca1504084869f126a14fc5d183530ad61a0c33f90f888270be48ed41658212150429e8ba702ca14ac294869f06a610362b286c487ab150408483530a7a2e9c0b2852b0d3e14a436243c180b20f2a1dbc3ef07ce2fea0b2c1650d3e150408489350a7e2e8c29e8ba706ae45c487688bd06de1c621b5c105078105961a981090a8214f45d38165020a1a7c49a853f1746107c1db8b7720de0dac2af83d5206e44cc95b43d58eaa503c35f9143255d0f060c18146876f0d4c08485410a7a2e9c0b281050d3e150408489350a7a2e9c1a98b7720de522c1b5855f1ff652f21b5c71924e214121acc7b506bd0cb690d873482130cb420983530b061624084877906d6107c1db835907822d4c83784ef21f10f061968413083e04241b583b707aa2d4a196c10906d6107c1db832d071710cc9e5432d82121de41b58359065a0d4c8e0836d8f561e9c35e436b8a7e0424a628bc50f4e042429f836b065a53145e287ab0d7e0d4a1b5c35902120d4c3b781590a7e16242c18b8720de2e6c3a58bc906d61ae42948bc715ca276417484f722190dae29f810906a6160c2c4841f06b2104c5b2857d170e41bc3a583a907aa103c1e089450efe1dec29c8bb113120fbc1f38bfb0272036489f435986d609ec29e853f17820db41ac8b092102505c839436d8a7a107c084836b07162d9c209894b0a7e2f0413d877b0ef20d4c06e91ef21f20dcc1ba91ab08b63f3c07a81630fe60f0c00e43598a7a107c084835906d60e2c5b3828506da2d221c5c53d0a7e0edc5e0436b821214f429f841f17820dac1db8b6686db042429e87af10ad0dae1ac836d021214f40a988570f4e1ebc5e7836b16910db61a986930ee21dac37983950de10dae45a882924d22b9a1acc10906b21dec29e841f179a1eaca3b885886b3) (ReplayFast.packedGroup 6 0x3dc483890911da23fc3cc869d0e1a0b5c1968069120503de0c3829301b63e2413a40d580360d041a180f701f603e448888ff0a0e0a4c06d907681a7024406a91cf002a158c1a0834304be0c3c06980f701f603e448889191216141c64b87070eee1e0c4778917234e456417487990d9e4434140869d0376230445d821f1162220410286f10c6616bc8b2891481ab0cfc1a1853f0a824be449940d3a39e05f42f08c970246034c06a815d0c52325c16b895302aa23e20aec33f0686132448741238ad2157435f830f0f7e05743ef88131036048c48c88ef05d2437c090890d017a44e2091c12311fa256c14093448247231c187809104220ccc38682d7024647349288229045e23cc57587990d9e1cdc84d87750c6e424a2f0c30f239e05f43f380d301aa18a464b85e111ee243c45a89468c5342c44a445e1867e0d0c264407580ea15a42ae85670ac6239a03ad1492372234c0338113003201d42ae85670c5225446f3860d11e9073e48e82950bb6234c08981cf01221ea48ac8509058a0bc40be85690aba159c2b188e7126a244c4a88067010a10ac07c91a2839f00642b381cf1b7e0cac0b182f103e645d20e7c7a90ad2006c00c85670bc2069c11f915b03e6073c8ba875923e917863d480190ace0d041a185e1065e0bc43a381f321ba534c8ba45e18c820c640b18167114241ac3ca826d2255176e8e8891c853f104c5058b62852b234c48e85db21b617840c2829f0d360a523d9c62f039d178628b894f063215a400a80190ace158c2f086410f5e104c50581f30e462d8c11081bb04da45aa2f0c0911052409c3d688e10bc21ecc21f895512a2239449789230b6a10ac79448e59cba182c7954829929e15742b3862911ca23a44ab882911eb183c49848e5867a0d04472906f109e24b2472c94f0aba159c31488290c1618344724829867a0d041a18f1f1e663d048158f048d3715a42ae833d06861afc2564517830a0ca42ae82f903310bf60c282fd22350a564938517129e06142b480150032159c2b190db052a19043d78a0b218207cc3918b6304d608840dd816b02f2433214ad0db0a2e249c4a78185002a158c41481bb052a1a6a414c517003246fc2ae856721b618a447a894f0ad20cf41a086c512520bbc0f98829027a213c67388e49253006403c902e91eb436c64b88f4924f145c4a7818521b60a7c34d4829867a0d041a18bf31e423d0c79a84e71279073e8b281cf16c51a6e2b4855d0d7a00642b3833d068201e43178927110a24a4498892f0a1a1a6c7a1451785f22f3481387ad21b624fc209894f01220cf41a083430bc220a43d9843f1cba145c8038fd507b63fe22edc91d003201dc2ed48a18032159c3c1871703e608822edc8a10bb6024419e83411256250c6488ad3087e397446d80691c2a4e947104ad38f5200542b1862315a64374178915b0656476c9819458a1bb006c00a80190ace158c5b181f3022206ec8ba816302f205c486090cd84da086a569c6230032159c38b874503e62b4c8ed4c9186820d0c98f49438aba159c31787b3239e19044a182c51922236a4a1c7af0c82473c18c8569002a159c2b191db0656057c0b18167244a41ac3918942992332444894e5d884a24d2648c091126a01a40be834112aa1474866870d1c361f7c1d688151296324491248a1867a0d0489345db81220cf41a08e5d0bb622840d385690036157400c85670c5618bc11f915b03e62d8c8ba8163039a36fa569c16322e9228672e8ad3114246e43d948a181220cf41a085db910a24b432087af114245942ed843a95a722f43d48ad302c643743118950a1bb0cf41a08885038e41ac4964e5d867a0d04899913f22e6221449888bd0f5243740e38ad30f0639728b9d13f0c9e47443d9513f8c9e15742b3862b227d456e3d482f127b2447289fc33d0682221449887a9234d44ce392864f067a0d043d99127910a24aa885c8db0a2a252a876c8db0a3624fa866c06902451cde16b8736a02b1adc9f240918c960cfc1a080910839402631f841c9fc340247f0847f202942c619f834325f142b61a184d709a2254c9498944a11b075c8b7508b8c7e10524a7c1052449145e28b850b129d249e19e8341110a249a3b2c0910ec940b6816915aa0df006403c50598536461281fc183247d40de0c387af05264302810d3c31695406e8c9880326711d0e3a787430f29400e17991628dc7169c37192a29fef41f40a34a19821650324fec9fd116a28627fad0f925453f06664839319593eae31f93e88be717cc2fa87949f534fb49df4f8b8aae4b727c4c77921811c0e3d287029ecf200c48d8f669eff15649684d019a0202e48394f6987b63e2a7b3d063043d3d9602193529ec71c0c3d286c48787022c1e14f6185f2442a7afd01b202d3d760c1901101e93d6e0b180f49cd73ea47ad8e6b091639ba7adc48d091e3eaa7acc7a926013d5e7bf84771f1138be0ff83ce9c4b202c712847f1c5d3d56021916e9ea70fa4010834c9ea3074c8b74e6789de14d2732c5390a6a398e27784b29cc3491c29c4e5f802e024a711c5f91c4539760b182229cb71094511436f867e0dbc07084cb08ca15aa72cc5730b2e4c42714c68324e12496100892484671de43c4867283bf0aa411981de9c4733fc0f7805704450f0e1e187f29b471d4ca074d938c7e50126bfc6d70e05))) (q (q (ReplayFast.packedGroup 6 0x48c4404099802a006c49f80990506255204cc019127e005446d801b1922252c2878098850743b404c420591f218dc4a98015003215a42ae833d0686081425684af0d7e02f446d88e119220a0c48e85690aba1afc3d483308507252c146817f05b6502441387e307fa144c49542058d362512069c019202902660688019067a0d0c04c401581a600544a240999d0239dc23c8fda802b006404c894f040a24fc00c833d068613444a588f9123e111c02188e105060a6c5ed9147002a0a2481e8f968507238400c8343120a09fc14180f11f2d0a0e19e834301e240f2102c019129e0cf41a182051d02252c2238e7309123f6a102c099127d034e04c8945127e134c4a9409980320cf41a18628803342c400c93f727f6114c2b4801b123e42b449f88f9192e24743d981430eea14b4482823f0bc209f42ed401988a60264858894512a2034c4a984d3127e00643d6807681a7006402188e111a601dc04883110a7e0d041a18143025a1dd45e18905123a1b443d1818105060c8c411881f102222049118707044e4c2415f894b0e1e244a04cc92b08a6006419e833f00ee08140a1813923b614b448e80430faa1bc406983a90bae026472e88d28de300642298077040a14b40a1813923b624743ea804300c6107c21b80990dce234c49a85e1010a46b204cc45300c6234c0c080990c62209419188e1051e254a102c93f08a6006403b81430272476c48e812d027e42c44a2833d067e134c46989530bae010c3ba83a911c2241420f8437050624d4378808512963e5410287d58f3a2552378c3410686111c1d686f1091a39ea3dececf1da60f6c76f47b3a82a114a3d6c5690aba04fc29687b28eeb04fc09c90588e6f3d5c24584751f311b3e0b480f48bb715740cb82a3067a0cfc1a18f6b1e963db47b885db14a612e4053867d2962114231bc04327f5114e229892a8bb70e4c1c28db11f61159e271935d0695114e2ed873721622514238855d0ace18dc317820b08a61b3c46d87bd0bc11b3e39b90b1128a18dc2b3855d0bb618bc10581130d9e139429a45db8e6e42c44a2852d1256236c31b875908a615740cc88f905b6176a39bc7ad0ad2157439b86c5127e0cf41a187751e6a122c77e4737927e1cdc31b892a8e6f0cf41a083430ea61dd439b8f1912560f7477e47bf8f3a3e52188c30b0622005447540918c6618d449a809111d518de19e833f068618dc3df86f107c61f7c7024637867e0d0c3ea863707ba389c25c8e128fbf12e46ff46f1867a0cfc1a083430de11efe1fa83db0f7d1f5619e833f06863f7425c8fc48f7f0cfc1a083431c2212e470b45e192a6255447c82dd0bc11ef62b4855d0dce24fc06787b28d37134c49f4637867e0d041a18ffd09723fca229c4530c6e0f7434d47b38d7e44e23d6d0b112891dd619e833f08ea11dc25c8fc68e6f0cf41a1880b1c0a11dc70746f19f9612e47df469b867a0cfc1a1869a8d9f0cf419f83410686252c8db8527122624ac4aa82d708a618dc1ee869b9f4e12e47d24637867e0d0c6fd84b91bf9114e19f834106863eb425c8fb287fb05fc07d812087771c2c3ce8734866705f490c432d80ce34220e7c16f0f2903563808aea80df01bc0fb80d480df0cf477f806f06823c6a037c333039e01bc19685690036157419f8197033236c40df81d30416080c77683bb105a20bc82e87b707fa43cc15382a904823b0a1feceb51d6e3abc96f8eb887770f7401092e308a60d32199c06f013e3bb41998db10aba065c7a8806f013e073c196804b07ba008400d833d067e0eec41b87cb00e22eac08980d10086496c2548f0f11b10eee1ee8021067a0cfc1fe433380de271c6d8809f039e0cb41ee8021067a0cfc19983bb07fb3c441a643bb809620dc3e586b91c990cce025802106660cfc1a18fb71f5e39b474d87bd014a06248bc41cf8ae6073c0eb8f3880df01bc2bb85730c6d01be19e833f1e7601bc0e781d71e2101be2f6832d00960f74010855d069a4154416883710621ed441c87cb11220ee41dd806f00e2424438580fb02fa1e6c0cb833f068607247868f2f198e3a441fe90a48c6f36c480b432d8aba065c31b80430392074c478869b24b624741968ed88d3715748788de08c6f075c19e833f1e21114e19e833f0686114c1c3900b08fe406222ac53f0a7a1152314c0cf095d17865e1891c8ac7325c48e45179ffe145c7e683e11c0d145e1ec83f31c3113ae2f683db0c2912ee2598757095d0cb613e828b12022f6c490430f87ba378214fd099069d0a562cc942084db1e043ae420586820d0ca614123897613aa069c33f0682422a03ad10b12a9005648e807501a6005446d88f9040a048c8e782f921b6409c3d6826d179a238a136c953116a2f3446e422f85de40b2091c55d012200642b3843f0c5601e40914205837e073e2ae8196834f0e9c220401584be00540d391b911a9069e3d7855d0ace061486d8413141636fc5b187b3225500563d780150ace158c0df81bb053e236a0aec79f02b9034e03a80d312390576042842b0c6616d43ea4123867a0d04706892a81a7034c091851682ab09b40dd41238526241206ac55d0331034e2ae88d7034e065a03ac91d052a073c03a91cf11a6024406980851276242c64b80d511e622d449c40d380ea473c469850901a603560be85090ad2006c64b824101aa) (ReplayFast.packedGroup 6 0x6342a18b8b0a8a2e1c067934b02462dfa1d8c18d13a10ebe3be816721810a86150925487433094284816f02ce0e840a3818d13a204645f743a5831a150c5c98b8b0a2a27421d0cc25251e063428483a126ce0e945338acf221234141278dc6874b1e143be875b1a9a315a1d0d28f0a86151c86185090f0a1df41d08d8514ce1d6c9c38760874333140c685432725069e567818d8a8e0e941d0818d075e0ec469c83e5034e35d21d8d18d03190ebe1d083a50a8e0f4c1ec83af087224841f543af87b20f4c0c6918d074e34f20c6c3a1074a32e41e983d9031a343469e418d874232e41e983a5031a0ebc9c08d5c875f151c1d7418d89620e8465c83a50a8e06341d7c3a3087106361e9833919ae112c3be878b0a86151c9ad9153070211c46c788511b361bec2b886e90df2362c9bb9367184a33dc0c6867b253a229443e83af07622ea237cc5450a861be2428cc5d0e4e4e0c6c584e7014a12e497f90a48df3139c42844b189620e862a18547267e0e841e344b1874a34341f543a5874a12c42a38543078e32e21d2c3d307be0f641d286f91246199c8a68d5092471e3c3be867112434d6c69e46f9874a0f641e9878f0efa19b42a3935b087634f21d2c3a507b20e8c65843a587b20f4c3c7877d074a34f2258c78f0efa12c437c892107a60f6469e83a526b5248625885f70df235d41f28d3926b61e3c3be83a5874a19ca37cc4b10bee32e45f086f8923f19e433d8d4126ce33b237cc3d9196112c63be83a107d612c437c8d8507b2354237cc3f107be34e21f5c6f907d60f7c6ba46f99b0a0f4c6cc44b18ab2159482986f2874315642af85430a8e4dcc86183c9123e00441ab936b0df20e0449084b107d60fdc6008c1b180e302c2ba83a119ae003460744b1923e142460b83ed1b320e841ae80bd0961248648f850902ce05bc2558147124236dc6258dab182e35bc25c811918cd24861f583f726f2301a48fc91f1aa20fdc5fe491f87e20fcc60b473b8a861cec4ea89d10a16276a39dc54325721cec5bf46ab80b603cc9b141d58b0207520efc67b0aea1cb42f786ab114a417440381de923b022c04788e492331ba41c98349106620bc44c87b72045245e1fb8f04922b1ac482492a0807700ec6e047d380d21f4a3e6c06723591da647e81468803017c30181f0813702140c0806b238a0eb404d876908021f32489c08f003924460298c6283ab07540cb46a5921e19b2216c5790d5250ac455842d0d49243e3c4877b0df9243624e911e92170bfc0a645c5a6760a522e1c5c50a92170a484c1ff209d168e2d1943a802b00547ae4907802a3e72482c015244d173e00a85ce92070054a4d45d5802a17521b8c01506e11c6600a871889c3005427046f3802a1bca230c01508c11dc600a87709203005451a48ff802a517a47ec01523e1032600a80c88da7005436948f9802a404247bc015237523d600a945c91e700548da48f1802a38ca477c01523e523b600a8d4891d7005493048e9802a485a473c0152385239600a923291c7005488048e1802a481a46ec01522a9236e00a915091b300548a148d1802a234246bc015219d235600a906c829f00540a748d3802a42ea464c0152081036600a80d881cb0054072401d802a00722b5c0150ad5231e8318be31c3a521a462d069060923063c18672839f05b40e747758ab61dd21fec48707f922861ee94ea912b1c54464442188425242161c107058520a62bc8ba2903b0604a1346438392524a1e1c6430785206e0848c369033042465e4817821234ea409c1091b2920460848d909017042467a47f18212322a3f3c10918091f7e0848d968fb704246b947d5821236223dcc1091ab51ece0848d8c8f5b00548a547758ac24f8a3b3c27b289d1cee28c94428bb317649e0421381fa084a39ccf4f06ca37aa307c43100d6183c86b470b858e09f4565470782123492378c0dd28d11b4676082a91d4d1a6ea0d83008d3302147ca46378f423e52314c73b0ece1ce2161c235058516862d081d12249178601185790fb5176e3308669290515a65168a248ac72db44e5851516cd15768c9850f8dc63fa227bc1890b2e225443e44538046114a269ce4d1312393a256c023014a114e3dc834e863b1e749aa831c888f166427b43fd891611dc7ed4343890e12142398fde8237046c73f43418a0e140438a8538867f00540b8808b011e526c07a433d867a0b7416d89d6867b2b8417189ae8663376c77c83f51e3d0c462bd8626850715e41a7425b8f564592102c7ab2565048e2238cc482431e0c3af40d38d321a5480240998e2e0bd489a40919e82237c78e40759c6e387c7e983e31c1d01be0b8841c803718fc3364019a1ca1fc200ac06f2162006419e8343002a081446d8099095a12bc0698693017a23e44aa82e9003601d44a580910fc623141dd8562812303ec090817d11a5006e00c82050122254404c80d312aa005446d88f905d20d0c19e84af017a12b4349856900360d048db84ff122609048a289050452494440c880d04b609ec13f90fd0bb22382048c019040a0264069895511f20c4400a88db128a14fc2b4801b06820d0c048879b024646dc27f891304821c1c8a289050da2205a091c019040a026406989550f36024400a88db11f20ba41a1833d095a1a4c18889450a7e01d44a580fb0e1643ec46288bb103a)) (q (ReplayFast.packedGroup 6 0xb946c783a719ae15cc19d8da1286e1c9a222c16708fe15cc635883710661f7444c835c8677048c07d8cd1191e0cec620435d82ce125c01180bd068a0c2c07d8cd10a86111483a9431096614ca19dc16701f633442aa93671b72145467d42e5824605d64a68d8e82470b9419d8175024612e46c5817502ce0e1407d8cd10aaa323c9b38d9b19ee145461c42e599ae05d409184b902ce0d1407d8cd10e4e321c6358837105e1f743db82e50aaa31747a892cb1a250b960b383450e4e321c0118cd706161df43c586fb05ca36b49b391fb1a0d0b96185928282eb059c1ae8cd7072615cc5bd84591aba05d468687270c9e008c1a7882f0f6e4b2c1728d0f1ea235c222cc35d19ae059c2b98393112e0e742b4872686bb151c5288d5d0677151c22c417582ce0d1407d8cd10a7611d431c412382ce15141c2833b02ea2d9409183a71aea196425f933f271611246468d99180e084493e87f925e5048e0b383850a8a0d143be878b19ae1b349c5812326e62ec437c86fb09662f1c05e86e906ba306a37cccd702ce03ec6688c5d0952429461287b5105a31aa366ccd702ce0e1407d8cd10a8a1b342aa8c5d1aee42943da882d08ea31ac5d884a918491b3666b877d0a8a1e2c37d8d870dd22f1a32cc167070a0cec0ba8d7518c24cfc9c590a51b32301c3da882d25e5112601881d1233d0cee18585450a8e2b5a091c167068a03ec668853b08ea321c2aa812282eb05d41858545159905d618585450a860eb4571416781f633443be85450f16150c2a3816702ea4e0460e833b267a454c8c6849919ae1bec2248d9b1aba35d46c78d8b0dd212e43fe4449999a1df40b3878b02ea463437d8cd70a8e4d6422486e924822e42224c0fb19a205d419d915309324e040b384491ae1138e1c686e90ae212e40068b88867705d48c6877d02ce1e2c37d830b19ae0cec60e84e32506366a271c33b02ea46343be81670f161bec66b854709c619546e386e92471138e19d8175231a1df40b3878b0df61e3c60e866b19ae4e042a38bd10dd235c46e38c851b0e4dcc9ab8449897236b219dc175231a335c225878f183a1df4335938102ce03ec2a1854718fe36e46b28da11b6e363c19b86790caa32146bd84bf27160f1c64a8c0f0bd607ec19d417582ea351219dc449111e4b9a0bac5450a8e05d41c09339067634d221ccafb033a2a120bac17506162b120bac04302ce14ec6aa891f061605d42718865114e1aa42b6819682eb059c6aa86e91b62335a0b3c0fb19a205d40b38543087219645fe8f5101ea12a461e46598cb20d7421c8d4501f633442aa8d410a8e294469a84b9061615145724659817a05d40b38f5101e918e62aa8d608ad30c2c07d8cd1286e362c2aa93671b36145467b453b81f63344643853b1aaa313423a8c8f1b5914ee64380fb19a2122c23b8c2d191e350228ac579100112c633d8261261e41849764467840206421d8c5610d850d6e33b824086770c2c2a2854715b20d6c572430b8762119c1858c250a2a12c42a2854319ca3334650848f2692331419d867903a636c471790e922524d0c66b8cb117de33741fa853b0896112463b453b905a05e465845159ea20ec2286c25f0479119e2868467076114366d8872704ae32aa1d8c3b1194912c61d984b1184d0c7e1c6831e89630ecc12784679ea2339221cc0fb253633421d9cc251b620eca1f5c56914610ec66d8827b18610ebe0fd938c82df028c0b743a584c2219a1d0c5450a8e167c1bf431f8972076495d8808861707541d942e588964c52156c55120a90a8619782a483b312e485241a78a8a150c68293491b550636127946682f315cc011835082df23ec83d414b851e4b6a091c35d181503f626a8bb081f703ec07e818d02f22cdc56781d9163a0b1c0918543171614240b3816f0a8e052c69390c3054103ee07e8543031a2e2c091854701f614240b782ff076233142738cb92186464207ec18d03b22c740bc8b3702462b3c2a18b8b0a121e143be85470e760e944e8817f01fa2e4435b875b267a069a07ec2c7061615145c386cd05161e84a0480fd103d07660c68179166e048c5678543171603ec0b781d9074a274417a924f05b612fc69382a189ce348a0ecc18d0246150c5c580fb0a12059c0b7854705e6052c86181a7834e3312091c18d02462cdc0bcc0fb0efa059c197902705f60e92091c18d26ce0b9458e8acf0a8a2e1c18582a1058e0e845c886cd0f4203f440f8123063d03f62a18b8b01fa1c3c2a38b7702f214ec40a8881055a18cc31c81d9171e45d454443a1a6ce0a840c682e5163a2b3c28487850efa15142a183a117260ebc3af886f08cd0ebe0c680fb159e4d9c1728b1d05420e845c982c70a8e2ddc28487850efa1e2c17f873b13a21adc0bf875b0c0e188c5c786330f464ecc4129471113e16bc32c43a18a862e2c2a28b8718da451457f42e581f61e140b782bf05ea0bcc1d242a1831a05d43c5827b04ea2bfc13e8ace834f139c65c40fba40203ec3c7877d033216043364193837e064a091c1811305047e008804481f706341d0812302261cec1d281a7017a1df43c58a5d171e0b9407d82a11722047c66b85b5234e287208fc0bd14ba0b9407d81d5075d03ee2a18b8b01f62e3c52e8b37231605fc41387e3023e019c4c143b1831a150c5c58b930a1a2dfa091c3b10742) (q (ReplayFast.packedGroup 6 0x17d43174be387ae0fa41e88dda97c315cc2b78f0497a33a7c76f81fb1ba92f361ca8f0286cb374c1b28ec89787061c6df4bab8dba46c25d4c1711eb50ad602d82b49747130414e4b898c0a15aa22dc45b09912e1698e853496f7015420e45458a8a151c25946ff8f121dec37f4b4b8b3e5212578c78115e12bee36986fa95eb0f4470d4af18c0a1b72571c58b0e012b863d3866c8d8b160c2ed86c495b316b42b54ad78a8a48b2537c13314dd2b4e55e869d1695294658d8afb14a22b12352c7ab0d4923063bb88c083df07bc566c559033129be0cc812714dd2b2e2a290e695870d2c2a14a378e8e28da544c6dd053900d601a81ba927f004449f4a6f8aae059a534c34b0375297653786df0ad523864708b4a94a322d45b54a439f423d7a348c7190d2128ee1d99118946f1d4414e4a359cf239f2516cdcb1b9e0f6c6e646dd8dc21b742b54a2b88c214121b8c37125a5283e85492f88cb3060c32c4a0b9c46087a492c5f90ad506564928559032926be2c3862e92b72bc41408b3092af015c049494b9296255c7de86ed1f71255e37586ef1f7525563bf87910cd9031e8ab80c692a71b4c37e495180da01ac4ae494f808606424a6ca4f24c9252e7bb8f750dd23dca118c6eb0ae208c24a4c5f30c2618ba3b8c1830ee105562d48154928f094c5754945868214c20e5c1cb20cd250e3d2875c927f004c480493d82d6058c0a4493b8f021ddc37e492f927624bc4de493b85c20b7c4e74939827204b40bd49378306415a11cc2390ad524d6369830a92671d242a249318a8a15aa497c2eb166524b607980ed0aa924ae07980ed02f524a62b9932f1ea51aae02b86aa924f155403c4923a6621c042c186d2924323f40bd491f815a0072398c72b0e623bd247dc02d274d1f6606c87d891f323f40a448e185022bd246bca43146e28ec1428aea919f01740bd48a788c2140a44bc11102f521e67768de11e7a3cec9788f2e90df03942644867a9561362428c86909b120064008aea9057017402c8458885b10b411f48259fd22f6c2ce85e489fb13f40e7481f84c2233a404d0ab231e4d22400cac509aa2b923fec29d0eb60c5418247f994d2295a3f1c10b020e00723a1c0e901de15543a18077024a0d723cac57b25290f5e6ec8efb07ae3be23c7d3e928491e2e7eb94291e3e0f447824785a32643147b2477d862e036c0bd475f811611023a1c55511ce01da39dc0dd01e900e601c803502f51c9e05c868f25f51c3e2b890428e0b1624a3546f98af245a237ac49710f2438c14146cd824a05ea35cc4a9250d10e618c831708723142069c05b02f500ee069803a8b47034c2d146ab81a61aaa2edc0d30bb51a7e0698ac28cd7034c7d4465981a63fda2f9c0d30be518e6069903e8c27034c3a1401581a600521a9c0d306a516fe0698da48b77034c515456981a623e22aac0d327d9151e0698b848a8b034ca41454381a6409229dc0d322ed14ce069948c897f034c914445981a641f2225c0d3235d11160698704885b034c8ef43fb81a648fa1d9c0d324910e9606988e08743034c8f0435d81a643d210dc0d304350d2e06991208677034c37a430b81a6235a172c0d320f102a606980a8853b034c3ca417b81a605ea0d3c2ff020a14ac8fe4175853a0bf20b3c0d300760dea091c5710d524d442e040fb8ac21a1c13c940b2341034e1d98db101f6059c0118123083e335c2b982e519e620dc41988310fba226444880d3075612fc99f938b034e07041858693092e0d740ba430b82ce15cc091833b06960c2c6e38f511a310d2e5fa8f5118350cee6388f5118f5069e069938b267e0eac091841f02ce008c66b82e519e620c4448857318ba069c6e38c1b18e20c2e32a908e834f335c60f8c5d16f6034c9c5933f097e048c20f816700460b946798831112215cc07d844502eb05d42da86e91b6e32548478c0e82eb034c99f8123083e059c0118cd705ca33cc41787b70ae6112c0ba830b0b7610b432a867b034d034e65c833b0f1e1df4091841f0cd6059c0118cd705ca33cc4188891105e1edc2b9844b01f606fc0ba83350a8e337432a92bd0bda184c2dd81f7032a155c2c5938519ca32d406983fb126d0cee091841f02ce008c66b82e519e620dc3e580fb037e32e4896919717de07dc105804b0d7232aa172c16702460f4465c816702460fa41f3933f2716305a07dc17502ce008c091841f01f633442a182e521aa0cec66b857319e63d4c1a783d1269e11c424b852f271636143a98d8686770b940ba816700460cec1a5882b20f6120407d8cd11b7215546d0433b83ae0cea172c2e50676010c0918547256d0cee09185471cb62592172cdb106760b9441787b7105a201c0ba816719ae112c2b985bf0246335c32a86e7061603ec66883a103a6072466e8ce5194a314c3a9855527de33141d28ca08743151c61a8122867720bc3db817502ce0cec66b844b220d0cee19d81d7143d0cee0ba81d7141e175c2a3943d02450b966d88175105e1edc19d82e502ce048c66b844b220e4b0c375882d1072337409185430a8e4cf465c8ca507f6074c962869f18ed0cee0b38579270a00cc1d0858f19ae17043748ccc85cb059c2bc86931066226441b87dd02ea0d746b093670a2a33c20bac167024615142a3838107060e3c99c8d648247048c172838102e90b9609181670616) (ReplayFast.packedGroup 6 0x478ca4281ba851b28bc50e428985122cc41468ab6969f0b0494b4b33889615aa1bbd38906ee41942d3827690a31d5431746ad90661ba442846a78d5a152c3534b17816a0b02576c4bd048110c6218896e9563275459f82cb163d271655882cd15d927064e28b1705ae2d3a19ec33d13822aea56ccad916660ba44de4b1585ba2eea56cc2dd05b6273a169cb1505a62d32522c4b90b89287e2188a4487a70f4c50f8d05199910d62118434885710ac34c41e591c608940f286dd15b129465288bc8879311841e44d0d94320072684c55722490ac613382b102f527164dd89c495131d2439e8a889a0f192ca024d0587e65112633c16918cd04be09d812f02f533ee794838d1e1111be25a846f096533de230850699eb1d9c5754af18f122bc251ac55722cd16fe12093dd0b7d27f67208ef5049e3af225ec0b109791a3e7208ee31dea1a3c75e49f393e627f450b46fd8f1a1dfc37e4a2d945a28d41f183f51ce133ce3058bba99e315941e34ced9ca23d1c1278ec699cb4d3412082b7041d337625984b502a213bc9b849f1816a02c44f8823c88df13cc2374ca59c7e3b841278eba912f00ac652432586260c941768896994b165c0d24917994a376448b8f00994b32941f883f31bcd32967a083f51bc530b63d18698866332941984bef8f4a1bf25e6cbcd17dd2b8e8828ae3032d1ea63d48c2c8bf7398c25a43718bf6191c1b84cd79c8a3c5412b8ee488d313bc2344c7f98fe334601180211b91333670183e11f910d4e471885884d71034a07421b86a609ac10d4a698a6629a25e6cccd179a3bea666c38f198f0e4c7944cc5815a500a5c2cb85096532f625a8b7e99731d9c85f4c8b99163ca2188c5e30621254e3d28952934f269c5254cb588064b049944a89862e2a22652cca523ce379a652c3db194932c688c8e74994b0f8c6ec45e1994a3c0c7a38e510bc23b1a0b7c49702dd32ae8af910f0ec932960e08e851d1638e42f08e968bc7157c2ac85e29943260c5bb842b171d16862d08af70751325623d900c99233b8471f84971d9d323e6478c9103823cc2648ce391d1612047474c8f9d9e38fc2408ed6991b51346468eff09223cda1c4c7a50711323624584871e0126264c484d3091e3d0a645ce8d1e123b0418f8f228ecf1d9ca118edd0dd23b82643c779065d3216476841a98ff376400f8e42836306c44744c7b9706286c2da8b8082bb05f40ae48f78dba23da4c3c5b5130d31de7838f2107ba37a2187cf1b061e3bfa638ced31baa0f747674c6da51a01c40258ea498cf05840a24929872224a2258c255096105be127816e8f9b0b7c3e6409b884a026a3c2c0db27cd077e12681de895b1204256433f82c60cfa006c38d001915a60c1856887a7107c1e946f58b561e12347c0230de903ee34780fa8bc3125c2f0418d892e06321d7c021075d1dd62b2877498c708048fc419584020652630c39922612f8e21591828fff0e7ca7d434b89de12642ac83cd002e156c23642af855e156c0ff855927fe07ca0cdc19b069513de2b784f68f3f1e6c68b400d8ae2003232ec79f0cb90cb616f832c8f9307ec3e445ad86721ffa28cc62111e623642d643d78a3227521e8cbe307ae3c5c1ee8ddc836742040d9829083d307a41f38f6883d33e3c1e88f92820f041c0f44c5d830644dc3ec4c2787ce309a62bceed1e763b0c79e81df1d51313699b9348850f3a5478981d91e65052e0a58af3050e2d0a02dc05700b61162625c4b3096a14a42374b399e763bfc75490eb1bc129ae3428a6a9363312c62682dd05c626c257ac8e723ed287e1e98ff91c420f747ea43d387a62bd2502cc57140a0a2c1448a1e940b28141468b3898af27a41448ab898a750044e243efa4f232221f4c3e91bce45f46ee43e987d23bec1fa8f2a87d30fbc1f48f04989b2af417489c2989727845a682db15d927065a282e91381310629c853509e612ca569cad3169930f617a90ab0975256e4ad827d27f130e62a384ca980307fc9f84a078b124de24fbca2913ee281a5c4c3db1f1907a60f482c0897b02d40bd40fd81fa2ee2085c017021612f2500ce8903823bc24dcc9b914022af41688b14940335a416d8ab09373270c6b489b88a33146428e8bba93f327e451989ed146222d45004a518a3a276221cca5116d908e621c8a1483d307a411c82be8c0315943008c0105392bf646c8b88950f2a1c0ce8afc986f016c0fa4c3587261452563c9ab156e0b8c5634c258a7213c42594af5984a43fc57a4c0b81920a7252eca5d0539289e5238a2694d71a0c05d4a4d94d629321c4c6d315f61cf414e438398160e2478683831dfd0f2602e83c8986300e40dc42b3856616fa144c289051e2baa616c71505391d863c1876094d74ed453549a794b60b8c4d3469b8d360c22613c57728a618521a5cc51069530967ea90ff1c11307e0b4806111910436086810b0e45307618b88c9003a05ec05a82789837118442043ed847e4a221e9c3ed07a60f947004c17871e3e6a22dc6df0b590386070845a981f19042d24c0b9e123bec1c28f2493e30c540bd45b993e216e21c4c38f07123bda603c779264902a605483b30965111e06c801d015203d219bc337088d2a762c483568b7316e4575828f153930166ea8edf03fa3b32600c59d0dc92ff63d3875c97eb49dc73a4bef9e720e4477f47458e8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c15281b106622cdc4c18b91151a18da2fecc7f1e363cec9728efe8a8b34ec2a290b305f623d41db45459a7617243d78413062612d42fe860105261512300cd95031e44a48e945c98bae17222fec4b50826399469d91d305260bb419885d19a6a2b3a2e4d25d0409151633185d10b9212d425985451cca14d42b5860108ae17f257ec0f301da1552300c5c90ba22e1429a860115f9365620983b7170a2362682cefb1a0a3c92507d1e3141d364e2b983489b23331411d442d9b9237a41278dd2847708ec2164d8f9d2e38e41278e84949b393c762824f1e8527de4fb807c8be717cc5264d8da86628926c3cd930ce534162468e48802b05c400a49078e921cf430e858317561b743428906863f3a2418f8ee492533dd47b58f6f1bda3a642cb89288a23144c4e889e10a22276a5c2cb850a7110964c68425173932d63b38a1f15d5016e02d88e4984b085c4ab49358c3a24d259fc059190909ae3a9826a96332a847e74aef8382361a523d0631a09191e1ce8cb485671ddc15941df83f2077a167c2cf148d116e323845a8f530c4c3d44a4385e23d62300c715184917f62fe86008f1f0e043c74a0194023b320d9c1b327110ace3c182b291f32bbc59f42e784f6290a16cc04111f10b3e16c82cf05ce2c6258bc23f162e08f248cc571091624626c5c23f047a02d4889450b8a162b726c4cc890d8e036c31c4d878dd61c3a6c2c8e304411b463688ee89af740046bac04100392a863bc8aa0921714b44854a1f9aea287a4bacaeb12ea39a2083c23f020e08f218ec49d063935de7668ee1049a3aea6bacd731caa094477a4d7384a609547204a1f9d9a3b8412b8e3e8a274fd42894989943e2baa080c10100c1134e018804488bf26242698f3d092a3cda05dc0170176117c1e64d71822e37a2456c1dd115a01246ed4d6fa0a237926b4c1a911d129165228f22837b23a40de4d659de21ba477a4d61815e21ba6aec31724d9356e099812706b9355600e86ab1a7135462b9936c84770c5411d4d4980660e74a2b4cc78b0e4e3a5e6cbcd198d35167818e511e8e14547634d4196be16d45b04d3d995a33241c98cd28867110c2198cc79e4a331c77d4d3b80864d1a64ad15f192a52242ab937a96972d2ca3492528a272e4c2898bce8b771cf43a485ba9a731eb410e49b38b6a26ca69acaff17222c7445a8b92815302a46254d27a14e12fc72f80d0863b151c18e4d239bae3b8c1ee8ee69a1f3acc3748eb09943457c9898764886b10d45a84ab780e600724d5caab156e0b2c4d54c95a2be522446893eb0439108e2118ca087cb0f948c08f2687cb50fc6ec83e51bb9314e0b5816302892f1e85484b297471eb41104b4da1f21e345a64b2980b24c62588c313062a4ff250fd3f318a526fe81d90a9095d108e50f898b08462662489c08b12250b4655c89bf05a22c42485c0cf121526d616389b490af106c045885682431dec09045cb8b960a92590d14f2679134626b84d1178d116e1b9845a920f066c483459d9a2a348a09ac135025205ea1fec59d0c250c76a6584f117460ff2166c2cd06391a3691586c70d1a48f213cc8c904f12c4e009930287fb151c88f434386860ff223ecb13168a0b1c590434386862ca4248847c96530d0c64a8fe48a17142c56749c5938a0b4e16982dd058e2ca255dc18315752c7e94990730549275659f89d5058e47b458f4b4d81ba132c573c77915cd2c5658a8b3e938b271455e4af3a66e505c57943fd9fc20ff47f58475201d2bce15e82bb0d164e52577d39d166d2ba6082850087af0f5c5bf49d5967e0b6c4ea4ae78f021e2452e450b8a162b9a559cab3282d2aee0a69111191103f607e942e95674cdc8554aa3816e510214ad05f05292a863c087890f1a2972420c5f7108127c64f8823e88fb11f47ec4a4d8b4615aa218c431159d26ce4d98aef05ae2aca218c43115d127de0988926938704e4096866a8c2b343c30a401b803619ba4d3c7190a0d222e0a0913c85171a844458aea84fb270c4d3828b04fa2c124e1c9a715e60a045a1414b829627da00dc01b087526a692e8fe892d32dac1458b2e885f10bc50e42df85be2932470c96900d226a2175c98300ce274216fc2df169a0bac4e142df85c20b7c4f0428591c22bac55e828515452a7e5c884d5170d269e5758abb050a2a824bac97504aa092472b49759cde091c7a64167807605ec0b3808b00392386470827d05162c3236ec6dd1fd1259e2dc8ca291eb23d489a495b92b6259a069c05701a5259e5758a9f050a2ada3f9c7f312e925466ea83f31db524be49789a68fe725444b3416582ca0df4008808f10ae1fca064c0c92139349600980930979348e203817a8e431c842974d199dea3bcc3958eee96f7013c5bd4ad99ca638ec0fd8dc8958f2b645634d179d3e0084689c5ef23ad10be21789649a1f42241a64c1f82e2307a50bca171a1e0fcc1fa8f9e9a1f37e41f88df49a0b48f499b94649873156c0cc49c184ae27025c4cd0518720fc45c44d059f0e3e7c1ec8f8e98733e0c1ef8f7a8aab155403b4a179f0e3e0c1fb8dee8e6f1cdc7c044e1969615ac2708c38836319040d84a038c822412144c2891406279c1458a1693831cb497b41e983d23e1ca288f7c937726ec4e043a1a25e0e848874ccd87b23c7a51dc19b1861130e2618a3a86ef52241bb4a2f81ba) (ReplayFast.packedGroup 6 0x3c1a1e8cdb107a100e61e8803903061bdc07a83fb21290f460c18039028a03d41e883fb83060bcc89b80d887a305148848700875b3c445a943a1881e0ea20a2c14505e60f3a10ac4ad1ded05160c180390546040c0a28f510ba6119c91e403981e2033c0658103062a060c01c83a500221164612882b009e463c10a8bdb228a1b6411b8449282e26d438090730aae162437a884f18623c44185c04316a5085618a810308b200e40c180cb074a013c81782f3042a425438090fd21ee042a10ac183062a040c06583a50072014c02b86588073050410a80cb02060c540c18bdb0efa00e43d6891312ae112487e923c842b050406780cb03060c2c48983fb01b21c840a08315207608fc34686ff0ac2156c344805f04290c2e0a08315148e1c8481d823f0d1a1bfc2b0855b0d12085618590a905724c2a0e1ca8b16f22c040ce81c30fea08521c4ca4f071109be25e826f1a1a2bb2137c4bd04de233c00e438f8fc6444a0eece7509662d82012c007004a077410881b885e30a6c38042698ef209a411d42d1875a2f8c44d865c85970b4416589b7058e26b2165c2cb05b62ab2172d0fd149e29a20d5c171124d043e18c86190c3e19842228ae7203619a48af880311ea1d9465581ab021e0e8417b88db0eb20bc4343854482cb075c0b2423990ae4cf20bbcae7098d059669d81770cce199432f857b212a186c11c878105ca167c47987190a8e43e40b242e5a12a08348c6909502ee186c11c82e50cce0e3c333865f0836105402c85ff07ca2d4a1c7cb5307a221fc1f242e582ee425430d918d0cce199432f857b070613843ff42398cca15ec172844b0b9e17920bbc1770bae075c18b8313054a0c4c18b896682ef199c0eb8cbb1992197c0bb8239071e31846564177997605dc20d842084ef307c57882768df3125c37c44d38e022c9a0e8c1d109a51f1607891b085d313bc989407180921fec3e28891260a01c416b86b0825704ac08f90870a750b8e4cf82e905c627924cfc99f05ba2682627ca5d0b4530660258c1923d24762620c71323792abe5578c399a764d6a557c2ff155e162461c929b06ae0b660c182d89873212c55741b18ec604d481881b0955f0bfca318d1a952f1d745704a7381964c1a51fc0d9127109b63bc826c927701cc3ec49318762162c4984711997e28fa2eac75b12761c4c38885d4947f0ad40a34213947e25b45398adb15be084c5574a95a88e0d4249dc93b0eb52a3e0258b848c6b0a4c0c389f08c6718cc31a8a8e83b7076c5564a7d8086110a53cca7514fa2a5c54a88b514f13096074856896671c0467a4b138ab6155c58992fa92671e9c2be873d0c32197c4998b32980f075c89844ad9c8a12b47854c0195da4eac1204b978cce512a5b1cc0721f1111618c87a7053a111446981ab16c52e560ce8e90818f19ec05180c688571e8c2154b85804231648ec49358dfe24d234fc69f20251d863bd87608d3f1a7c9de8fe2969335241db469f87e60fc471644e181ba1382268c29d04d21a7a059d119223e02cc07a40fd81fa1344a174b3d946a494a0f9c0d903e607c43d686388ecb10643b2843720352cae0098044958700b404944cd86e61332267c765083a05ac0b18171099e2b0a587c45b0e31055601c8154810f2d5c0438a84945b28b47784ad390b6113a398cde907ea3c1a072c7bb172e18345ca40a9896a24e407280a88dcb1cbc3988f488da73d043968f4289c73bac7768ef31dca3bc42718ef48c27300418441a38b2e068a2f3c5ef2859178e26085a70d0e1b922cdc8e701e90c462f385e30af6166c18886d30c251c8691a87208ebb1dec3c1875c957b0c4c7a88d5c936b3d8c38049ab958e447447445a38b460df2474c9ab11d20b6c4da4a8d9daa3ca40e08e8c945b3aac7a38ec71e063d14728849703bd16de2f788c48b6716cc2db8d4092df30e411e405d80ba0f2a1d8c557076125563428d8a91eb406c650480f81b203d22b7c80f0ade3fbc2ba8fec8adf15bc2b88ff091d32c3c4de48c58aea185c844907a8b5309cc13a85a923411f4619889e88e7315e484146018c02382c71a83f11c6118063008fed07e64072300c3f707ea3f9a2fec16d02d612f481c45c981b2239407a4545a4ae2312229c57108a5149608c852488a71ba435141b18f0e1d7204cc56313be13545e48c4f1781025e7838ea31d7e077c782407581e201d469d8db10cdd01d64a780751a7615141d385c90966026485587a724ba19b40e98c0f0b9501d61d38d3b0b92151425a84b3086e107c13d946112aa01d403181b10a5201cc09681430272430c229864122ca2cac7d188e90f2e0ecc03f85fd138a180459b80971305180639c809715a62cf43008b488e7326744cb899b13161a74300c3ad1f6917f64b789c5012e2af2229c4b501b201044e141b180ea151425a81b10c82448c03b41b19882010c9568d3b12aa172421b82a501b603cc33540759a7649742e48545096a12cc0fb8437083e11c413d83810c02044c2948183200642ac0218041054a172c47e8c0f0bfa1df4336807f17ba30943cb938f0c8608440d880a100ea2cdc7ca898280eb15b4516807508a61f4412787388fa32bac06186e91a1e1f5c3e8937f208d17f669d84370c9e23d446385fc91eb34ec92e85c90c86172a300cd3b0b92151425984b5086e107c13d8e651cc2)) (q (ReplayFast.packedGroup 6 0x390c726848b0ada161c72986e90d26156c6108e410e5a1a9c3518a1f0cf2392c854826703a6119c02280f31566004401680a90aa908ae2c38e531c9a1ba42c68e4309160e4c2b68dc918fe0fd41158e410e5a07f415686a28457163472185871ca639342458dc9117e20dc3e583f518fe009411382af067238ec56c872b21d60ebc19992ce804b16347218e4d091615b42c38e530dd21a4c1c983350aae38f433d927308a609341248ca51c8206846e48c7f117e20b4417905d0f6e13dc71c81c7053207dc0ff8e3b0bde43ac012822b0c910a660e38190834308241e741938b1a390c726848b0b0e394c3748319032638f433d84530aa6393c0d087871b9106862c38e531c9a1ba42c68e4309160e4c19a88bf105a20bc3db84f7034238e20c9ce4d0b1a390c24586e9063215b42c38e530d2616bc1578e3b03262bac35487010cf2392c85590a9054e0a6487591291b91064e2c38e531c9a1634721839309161ba419b85871ca639342c68e430726122c374831906721cac72782092252050c0df917f1c8e0f6c84f8d51106616540c98e4486730abc71d858d1c863934245856d0b0e394c37485590d4619e472590ab054e43ac6e49129037e24641f883db1c9e4a9472343198ada161c72986931842390439686a70d46093450f86791c7a392c85590a90172074c0c88041003a23bc181c92d041d064e43083190b0e394c72686e90b1a390c24586930ada064c71d82af1c82287c39686a30cf2392c855803303a623bc0c841938b0e394c726858d1c86122c1818e4103f2064c1ce8e488607161c7298e4d0dd21634721848b07260c0c10483379b9231fc1fa8566860716347218e4d0916156c19b90ab0482392c05886790322114c39283c506050cde43485871ca63934374858d1c86122c3498393054e43ac6e48337067211ac3c384b4867312dc26f43379c9a1ba4721848b0d26392c259867908a6154c3928e4f028614dc8bf91b68633161c7298e4d0dd21634721848b0d26156c854823f047a392c25980a1054e19e41ea84530aa61394392872d1c9e39041578e3b21d637240a18536837716541c685c083430724018834503421a4c321819703224d1c10885571ca606ec19b846d053650cc71e8aeb049a3904717820906310cde7298211034216bc7268e3f0d26122c3808aeb1ae608240ff83199b924cd471d41a18dd239320c9c5810b0e394472983910caa17bc61340899c7238ec10e808902e2058c0c983390ada06842c58e548343068433d86791c7a02e472541a19c8617c4026859901420c6410885ad066e07dc4938cd08327087c10e808d11a205c40b58a6b0342391471c8e550cee38ec04482111c8615e40c983399ece391a0d0c6450f1232541b78d06832717c419c818b0b321fb42d687c103ee064c0d0434b8696214a3fdc05912260f2a3fac0ad171a32240a08a471226362235cc13f25d61ae23d7c0a30cf64d8232ec3850cb91e463a585388f1b2abc827478784124c9a3bfc165124513ae2bb84ea82ab1e340aa44c3813227da0b0c161098509a63c482688d130e74344476981ae29ca266c6df09991d96045946e8bfb057c2fe42b38f0e0aca366c39f180d06d60dd85610aae36140da43258262026436642f985f20c923a1c9d5162918562bb8614816b02d4672472182ca2d2a2f4c5610bd1130e0b884c286c7160c5444295852a0d8a38fc67302ca19c238dc1e707491bfe3d3801a8deb18fc21d41f181a607c236dc2a30e010f5e36d8db10cde0f5c1d183b70c7e4eba1ebd1b90322061c81b91d3192e46e46d886db0f5e45941db863f0dea2f0c07886ff14da0bb420986c1271e156c11e83d71cea1a349d5943887af1b041eb8539149a2b7237fc31322de4e3c03a855b165611bc29d46f7a4ba47ba37ac6db1b6249748f786db1b622d2433746e593e6279a36dd1d323724d0a369c3cd167e0f1a171c2e3141a27bc16d89a489970594339437b899613242d3837a8b0b16145fc469196d61e84597468d88e232c2236cb13032d0ece95284ef0aca2f7423690c707651a2620193288ccb015451f928a8cbb12e45ac4659a7764c2420e878129a914765b6851d1395177e5878a5c87fb15ec9e985df07fa3e2a30cc623240117a636d86908bcb367461045dd82d6058c0a3427582e209d401a45cf9a321b9436945bb87e233322cfcebd1dea0924766457f84a603520efc645188106be2658b1f0ef245620b9cd77048a094c765416d858206bc38d86c6827b1d0c04cc13d03da33840b9809902da32b20b9c0630132067c6748173193e329c63981df251e33620b9c1ed19c105b62458cc8827b018c04c819f041204f204cd0e900864d6c2bf81ed06aa33240b987870f221dfc0b6878d0626128425384cb0eb6140c0678b110ffa0264696457f83da1dfc3c686fb0afe17741ab4545a51e19b20f6cdb103da0e042638d3c83db3d448b783170626010c93f895b194504f60f6816d062604f434d44e180aa191a263c4ab250112b6042841f1f2906be15d871f046e15ac0d786dc88974e7c25480398b162e3401c85e8888b160c49985ba882b3a547418dd1075e3a2a207c183008203b4097876885ab0b54249848d1e6d0b5672684851c9d0b3e0c18d7a85930b3c16a8abf14820b2455a42d58e4a289c16a82e115510fee75f8e43049e) (ReplayFast.packedGroup 6 0xfd417c41dd864e093c1b241c3a2763c1c3d78ebe812f03c47a8938f203e3514006856d286606449a381c303ba007405082671e0e3c1404b8ebf04ae1cb42338c7f0f5d024e03f80f11ea24e3c1c0901f1a8a0034020819103ee15642b69433268e03b4079827b225238bc117801d012602841348299122d09a617c832722762ae4568896b1e0a1e8c1b7422f87020164045833105f20c9c55c8ad1159210ac4b5411b813204440e2938f0ab606fc0c8811b269a24ac1178017011608fc15982690482193414d829d05ea1ec2117c099271e156c9a6892b225201042ac80f1203e3d44a19934701da03cc00e8093198a08bc5bf829981320cc42ce83e8845f33140789433122e2dfa08dc099037e07140208191268e03cc0ee801d023612f20eec0990d560c0a08dc07f022206fc0e2804101e2407c7a89433268e09ec00e8cc50236173c49e8763177e2d144c9833d0f4640a47ca411b837e04440e28041203e3d440498191271e15649a380f1023605162338041003a02e458f901f1ea233149c7855b0ab203c4a198191268e09ec9758145047a0a6c18c81dd216a0f343c5946d15ba1d0c27141dd847a0a6c58f80f12866077404c87b12616104426841dd8bfe1e2c56e946d08fa138a0a2c235028a0a9208dc01d198a50cc167820f03ea0ae447782a512860cf47798ee31bae0fd45bf4111837e0714020938f0ab606449a38f5101e603c414991d10222077411e823f05da1f8c00b832f0eee0b0423382cf0a72046a0eec099038a0e049c78559037e4d1c80f8f5101da03cc0788d4503ba44a421a891706620f041f441dd837e03c47a8938f038a0e0480f8d45001a06448e88c97008215642b69433268e03cc0e1822f0ace1f8c0ee4111837e0a4c0e2804107024e3c2ac856d01e2407c7a8943303224d1c07984b5096642a46a28111001a0a640e18567045f44dc117801d03ea02841338096853302640df829321524e3c2ac9347203e03b40799129053210d22b3c1bf01e23d449c7800d0322474464b80f3065e070c3bb82bf03b910d60df80f11ea24e3c0068c97052606440fb856d203e50cc9a391291c5e0be41938aeb0b6a1ba453a8b9515490c9e6c7824f0312165c75f8e9d1d920cd41a485ef0d2e16da17ccf071d2e3d247658de91d5a0cd41a481890b2e028c2f790eb105a4dbc89d41dd9ea207744d98aea801b003472a4267a276077612b824b1d95070e80f8f5101e2099c7204111813206fc7a880f1203e12cc0c891d1192e0a4c0e28041271e156c2ac934704f605ac23087e311fa02dc2378c3721c22a8c088892d041e0cc416283270386178c81981ce838712cc85483811a8a47bc3648789083a070c53c85b515d62a6453d8633152629fc3cd90ca8387070c2da8aeb1b1e067458141c581324e3c2ad81bf01e2407c7a8943303224d1c07680f304f6047c8988b2b008a14ec788802d03ba071464b86351a8a16cc25a84b308de13cc5e982f9190d071604c81bf01e614ec5959131271e156c80f8f5104f6071423791e30de20a920e2c1bf16be25dc5408b2d0302020ca1387a310463e543fb841f086a071451c92d30b650776788943307ae497433791ef083e11bc4bb911915022cb40418f950c6e1e5c37d81dc8aab02646aa45538132249a0b7c3f502dd11b62b6938e878334542ce83c11255071e1eb82a4835b07f4869416d838e11b2071d16f2212162c342903b089605b400880e3035a23dc36c90e70c3a47aa0b6c685191245bc884858b0fc605b226fcabb17190ff63748e54862302642fb86670f2a0ff41888cc71b46173449a41f1813207c2256c623152d0ce64c88bbd06722d0a0a5c14b14522c143598a90890700fc3f1417382e6167a18bc76703b90c567948ed51e5a2c9c72443138c824cca0f6ce0d16a5067e7aa844282471bd422140998132154c651409989be0c5418b819f193e4a440cf8c9f25de308494c8cc118a207042cb809919c21bac12a86790906048c1c094a8833f067c0f6926e833f16bc13d8ce10dfa1bac531409998a20c5418b8cad09be154c6518313033e2fac64f809919d209846108c73048e12b46709387194e0aa454d43138aa6328c26f85af062e0c4c2aa856724fe256a2b3c5550ace3d546704567995a00842a98ca309be15cc628823115de327c446929925de20d42f2834e8aa7137c2d785528aab3f0426f455383a62af229bc03f0039137e6d88cd2896f15cc90644ad892e12c222fc24924e50f563d482ca8457008c24b822a815304e402a84ef254a0ecc5ee856501510f163748ec2875f1cb48ae436f8caa3e5208dc14d0236173c22f89d682bb057459d4339985a2e820bfc7a102fe208c3fb81c50b5e16d41d4898f095a2e7a0bfc17f14ed0cde3748e9281ff03fc27d8b0920690cce04b8ee286332e044c08b35143631ec40e8fd103890ab64c2898712c10a661f483310b3a4df2133cef11dea3af47718c351dd908ae39c828283272fd45f94025927e0112006ce4d0b1a390c1c985590ada155c24585871ca60094455883505060d2484f8c7f07e20f9c7238e4f1c924a943448e4b001a3912012c5871ca63934374858d1c86122c1c980250456064c1578339041244a471d87250e5606fc7278143060e45fc1538e47213e20b4417905d0f6e43cc30685c2832708ac01281930b1a))) (q (q (ReplayFast.packedGroup 6 0x239c3ec4519820a060c06e82230632102c32c41f3819648d48f68d8900ae07ca286c0eb01a6083a23ec1812869078e3d681e308f900969c78559268e36c40128c37041d138e096823489a303a408844cf830605c4016808b0b3512fe01f8110897b102c019811088fb03640bd445981ba04421d9c41112050aae06e84c9067e107207cc0f90555026604c83b2815302640544447813224aa222c0990bbd0e9604c83a4881f0264207443581321992137c09904dd0e2604c8388885702642224415813224b2208c09910550f3604c8d5a878302644e140d38132034a0d5c09903550dbe04c893086db02646274177813205da172c09905c904ae04c812a86cb0264600435d8132134219ec0990b450cee04c84ce867302642f9405b8132016a18ec099063904d604c8134864f0264693431981321672181c0991271059e04c816682c302640b042f9813228ea178c099097904be04c812e85a3026436242cb81322972161c099088d0ade04c8a368563026456b42a181322b2a14ec09914dd0a6604c8936850f02644a4403b813200ea13fc0990d55099e04c85da849b02642a3424b8132150a11ac0990a7508be04c84be8447026482b42198132116210ac09906b9081604c833a83bb026414e417b813205ea0e5c0990b7e005c69241af8132034c0fa41a597b644240e582f0832b3bcc6eb83f51dc505766f88ecf1baa3b4c0ae8edc82ff092c1268e5482bb15cc547411b81322bf2088c09903062482062cd691209024e51089f513fe22d44f44089a2da059485040758c464974015c0990c461e9c605866c803306fc03a82111006024c0c88025070201042aa8019043e119c0f08e2f01e23d449c7800d0142156c2ab901f08da4d1c0768097017206bc1bf850d005500660498f5125a60062006c00d1ca100ae63f943310f200ac06280c119ae02241a7882d0fde044412b8d7082233bc444b8e888113376408b8ee280571f5c83887b510660a1c1a78dd91e0e3bf49788ee2803306fc0498075004a01042aa80a1070206440fb938f0ab6407c7a8846d268e03c4a1982110ef6006414991cf22b208f48948e2f1a8a31fc00681dd018a44ec3eb8f051bb24dfc751401980ea19043c481bf012600940208555002e0e049c78557203e3d44236934701e250cc079827b10060a942e5825f1a02307411a90ab198a50149ef8219083e0ce40889129003205fc5a0815d12e5006663f80a10422105410a802b0b3202240d280190181044603a86411006024c13d81bf004a01042aa901f1ea21e242e58cc501e250cc9c78557054a34049ef841f067203cc00b8c1d0432501411a90ab0f0606449a3875d041e4cb467b831909c611f456a896d15be0b4456d4025a71e156c0c88f5101e62cac0128d390f121dec9698e2f03c21e14150409380ea200c0df80931656280c08840b38cde108a049c1bf008201d4401916f012619044878767247610fc5464093837e064403a821f0446119c0ff81e103c605ac500925b15ea26e203ac1bf21d206fc0c880b300ea06fc0ca820903fe082c102946d01261c04788876702364504117856f1dba3a1c7708ecf1baa3aec76f94551d3e06242cb833500420d3433d85ef0fd508be575827f1619046e04c81bf032e156c077820b03fe08241f7934d015a0a9c17682f308b20e94068805908e20cc45029102812706fc102946d032a082c0ff82090166024c03a811b032e156c3808f110ece50cc507822f00822ee4a368a0f096a12cc6628c3d21524d2400e8c4b087e399460f88590ec908bea19811f16562d845aa8cdd0661081603a8204832b01d40ca8205951a02cc0498701197106561178195037e01d405987010ece0814133826982e62baa133c09901de02b49a3820f056e1c6a102c0b300ea0812117c075016604f4102ca1f166506560df9347037e01d450080b30126065422141c5827a31720cad46d24b601043808767087e070c16589bb0eba065410792cd0661070e04c818318ba04f407488e701a6083a0cacb7b00ed052e2218c84822311042138a8c812706fc8b781bf012644b4337811124ba51b48f7807528e63fa4a308195027a0f5c08d94330ece052c66284b509661dd42378787169d044603a81bf012644b405986a50cde51b492e8fe907ae228c7438f110ece2a1a059c1bf22dd024e0df8075012602cc088411b837e17847708ecf1c7e3aec28a838122623c42088d14107ae193c8b787670e024d1c0c88aeb0b7207dc0b98ecf1baa3b7ca2a81ff1a2d02ce0df807522820f5c238811101de45bc3808b9916fa161c92e866f28da47bc05985b90e6d044608d81110d06323a088c58b08e204441b68d3b0de5046e2f08c90822311c40df91312866162c901836d0de6188c47985190daa1af2049c075037e45bc0889433012504469a3819724ba156c7f486c6812706fc0cb81bf22de01d4380876707ae161c92e8fe9178e052a03ac099037e03c407980ed1ea24e3c80f9347032250cc2ac855b038a010404983d728c249743378075040a10dc15285cb180223bc16187e305820ac43fd866b06622dfa049c099037e07140208381032207dc9c7856d01e2407c7a89433268e044408d8d45001a025c8948e2f012631fc495840f0fc60c1439281dd0386028c75f8ec91d960d942db8e9c83bb10b40ee8f071e92) (ReplayFast.packedGroup 6 0x7dc991870686970c4467181610fbe1ecc2ba834b102e00841fa848b06a20814419881310d2122c29f84db070a1b343dc434b88d21f542a0853f069612643ed85ed07c64bf4424883910d2223c1aa8381035a1c1c23b881b091e136a23bc0af24b111a6234881709b220443d98477094e206ca548381296511de23488170f6611dca60885d10ca14fc1aa838109b513661fb851e88d300842d1431199c6161c26e802107ea52dc6618ce30b0e0c4423484dd004215d41fa8351106621d426c882d0f6a14f42d9858f1b5e08146dd86cd18aa359c2cd8c688b6715d42f28d790aea0fd42f282051b6236022d3c3f70b4d16b65c389d900d226522d3c48716fd14862a094e708ae2e7226ec3110b65121e29e949888d30c446718471090e11a45d783551a8d11a623885870622338c2d385ad09ba320405785bf1a6e531c29084690d0e47ba2dfc4710a8217b41f192fd1072223c92c81ad1a39137623885ad09ba123c1aa8c2a8b5b11c42458497187e02bc2d683f500420d1423885750a8214f45c5925f1af24bf442687cb20964a7c39292d48b5b07f492c8d288b4f529c2e680210916367c2d1c3f5296d167e29f8b868b37150429f939a8b330f8c1fa8d36890f338c1888487092211c426ec3551a850f8602585410a7a0f84a4f84dc8b2b14fc1c686e910ce4a9a2c3c16119b51536671848b0a7e0e149af82828623058418883a31a9e00846da816119c60a1c2bd431187460c4226cc3f729710c461d3831087b314fc26d431199c615d426c81f70702150429e853f0b0e352c010831107b20fd42aa88a11ad620b44188d810f6a22441af854d119636ec2c7c4ef1715161e1c08ce30b0e00841ec8555050e5364416458799c60e0429f839d1a66350c95386e9295913662c3816109b20e8c6a744d98b0e13641d183a71a9513661ce84d88a43100c92f8cf1298d136667185870b1e1ba41c085410a7e1654699859909b2218c41c885b25fa53046ab8d5f069614841fb8d668b33338c23b84871abe46246b345958b1e1ba41c0853f295d163e1d18d428b0f0e040b08ce300420f642c382871b6a358c2e085548b0f0c441c08ce30af222840b0853d0b0e122c5d78db51af213bc1fa8b8a8b0f0c440b0852107ea15ee1d38dc28a4314fc29084370b2a2e1c22b8b7e8a43150429e853f16e62dd422b8b7087b30c441c08ce30af2228401081610a8214f41cd857b050614844198dc31b0221d41fa94b908060f646dd457b82c2338c2a0853d09162ebc6da8d7909de0fd42018b748a43338c2bc88a1004205842a0853d050615c44198db51af221d41fa94b9080636bc1ecc4ef16e90c461c08ce300422d6c0b08da90aaa20b43da83111abe0e6c6d382871b3d0c461c092a7074e369a143c48b0ae1093664194e51a6d058669d852126b60c449478ce302c232bc2bc8baf0bca303460883d9040a425460942058a7e1ba41c984d926ba364a0b0c31119c64a3c9ad85210b4e161c10285a30b7e166c2d682870b8e15ec5fd8c2b1a86167c2c7847108ee34fc126890d02c21b7c39089251a961664641459f9a860e3484a8d4a8b1f150429f859f19065394424884510d220ec26c92a706be1b9c6a5858f24d5167e2fc87f30c5e14b42cf457b8b8e161c2bc857b181a122c1c285f529ca2fa42fc85de8beb150429f8845107220ec41685eb988a0d822d3c7e7102e169c3d945c79a66358c5ff85a78af2122c2f2459ba6b632bc18885bf0b0e16b4671928f26b6081429085c7063a0a1c2d3857b181a302471294c10b36217c392884712b253944928be88b8f30ac2bd8be48b7f19a43a7862c8b5b19849e8459b99c6122c94786792982216c45284530b36304a2bdc5790bca122c6654521a6b6168c9478ce318061f6c69b80211af2122c2b8859b1b0108169ad85a306224a3c671820517da007c2908d37092e35e42b8c53f0b7d1486671928f0622168c9ad8bed040a15c43078cae89bb14f41f08520840b18ac29f8633040a300c609857b0cce2e5c98d879317d21b9ca728c0d109221a426e42058c6617ac69b8d810cce15ec2e38b9727a21c942fa87930be208143738d791afa344484b82550b5a3482319c497091e350a2f5c5eb0af217922f5c04b1a96199c2bd85410a7a171c5cb93d10e4a17ac2fa8793077a1b9c10288491a16226412a86a68c571f9c3ed88170af2183e24b85e48b47168c40c45f38dd20e4c26c45f18a7a20a41f984912891168e2fb8311172e338c2c3862b19aa332c33486e915f62dac1c985a28bcb0f74a52884325c5178e1c98d788bc315e414190d1105e153c44445df97fe14f429f8c0d070a2d9c5ae8b650bb72a849224445872636ba19dc2cb088a13d438c84f10b560cea2e6d4bb1a7d0c469478ce31a762fb41888cca8b870e1c14185c1a1324a9a188c20b195214f41888ccf0e5e0474243852310ea20cc41485b3a95232ba188c20318ea20642c3853f295232bc2bc8021091616cc65b831119aa16fe1c986ad050516ce67792e28b5b14fc08b84dd10d6030a2d1d35b195d167e29e93b1176516761c392a68b37199c2a14599a54e416ca7245958ee614f40a9815b0ed62e2c53289970c1e2f2a275d2fd209213aa2b3c0210aab15dc96343b587b60ed219dd24b06750f0609682150781151e6d880188a870e9c221453b8082)) (q (ReplayFast.packedGroup 6 0x2064203802f067246ac27d8218867320642018325035a0ba4165d2f90b3d06b619281ad103200bc2c185f70672128c1658d3b02ca0d8c07f817686c701bc5f6853f170e2d941f984451b750b2e01788190bee0f7c2c1853d0a7e503c663873d164210141b182cb178200bc3aa853f24ae41a40af90c115ca2c1c591870b168d0ce601788190bee0f7c2c1839b0d06447c8d584f915420ce48f7439b805e20642fb83df1a760e6a1efc5830e9219a4313439b80de2064017832507be101413185f70b060e6c39e82ca84c714fc1318b648737206401785f70b060e6a1efc5f70b062c841cdc2d10c4d0c961cd802f173612a440c806f17da14f429f83df170e2f045d8826307ea0efc5b284371b460c921efc8190736100c0178b9b25f10e6e0d6802f17360e6c97c94e6873720640378bed0a8210ec5bb839b07ea34ec1ef43e185ae46921efcbed00de00846d48d031b6a370c0538475222e0812131c53f170e0d1c5d841ad805e40ec342939f04c61fd40d643259b5211d46da41ad805e40ec9cf826303590ba60378bed07ea0fcc6de4263805e14f429f84a90946495c8398bc0835b4e7c3428b8d09be0bdc1e886c0807300e49cf4185800e52d20adc53d1716276c034899680df32bc017858910aa01ba07fc403087501be0d683251a76353c5f681ad04c630ac1928819030a056c1ef843707c2350c174853d00de14a42968bcf0c162f2a037cbed035a098c6158325103206140ad83df086e0f8417485990a7a01bc5d98bb70a5633ca037cbed035a098c6158325103206140ad83df086e0f841748369005e01bc23c852f1a7e1d5c07f91f685d3044c00f853d17162e3c2958529172634ec5bf8d4f08f2183469f82e909de34da1f0c1ad030a0c941ef836910322fb4131815b185600bc6a38f791a86432426684c9091219fc1f08d3724e2169c6a743df97da098c40c81ad064a06140ad8c2b0a822ddc2a0853d174e34ec6a783f70b32351c27785291a7e2e7423c8d4282b730ac01785410a7a056c5d389d30232045c6a38d1d0eae14e46a18457296634fa0adc02f0d2604243b7815302b61dac1ef898313a2046408b8d471a3a1d5c3e78b9287bf10dc017853d07be276c4ee8d3b1a9e0fdc2cc860b1a8e10141df84f513c21d2c2c582ca87bf10dc0178119022e01a46a38d1d13321d5c69d8729133906165f6853f0b5a0c940d68819030a14f429f8bc129ce14ac21b8b87179234ec3948bc4830b0c940d6881904c606146a343258a7e2d941928bed13962d4c034897a864b098c0d68c2b10322fb42a0853d064a0f7c5b38b5716a614a45ae8d4300df00bc23c8d3f0d0613bc2cc8d4f0b064b5c476806f28d10f7e2a0853d16ce2d5c082835988160a62192c2630a7a0dac5b341858a1205341628bed02121dcc29e853f17822e1ca73810507ee10dc0a38bc5132a061432d8b46835b06b440c42e9a94a1f0c94f42d9a966357a143c84b1a65098e657884b005d09362a4835910c5029e33e80a708a908161c98573069d06b6503802e82c315cc1c9935f069d031e1c380a98b8231aa017c81908ba02a440c80c702c2338c29e802f17f6353c6a3872b035a093469b8055245e191c9458d330226081429188710f6a166c62d8c5504120b62126c3df2939081629e8113024a04c4291821510e220e442d80532982240c69f41ad805e02a4126402f8152338c5d781ac805b00bc0168324835b081405481ad04c604f4621426382c202a46de881919c6008c1888d7d00aa191c6b385c31b760e9c0e88c690b361ed441686f9070a36ba0d6c16119c6098c01181ad050e370c6da854d0d9a35b2143cce3004606b40b082871b69098e102813d184508166718579015220640638161182a30441f88491297221c443a87b5107220cc1da834918060e0462a8be70b3630345ff82050d76304a126c87319c506b62bc83f1152a52e2029c05500a60932054c0a9195d06762a0853f070a136c43188690f6a20cc2f540a999c6067440c80a9070204f40d6826309160e4c1c28cb7027a0ba4623834b8d9a30ba174c16100460c4466d426382c2338c6da8c3f1af2008c24b8310835b10d4203843a8153067467180a9035a125c112c13d187d06b60b080a91b6a20640ce8ce3027a30fc0118b5b0622367c0d68d788153067409e822519c6122c0b08c49015230cc1da8843213d02a6671848b1032067402a928b0c8e02a461784b3187621bc2ca865d074e311a112cce3091614fc9af86f8835b02a4945419d9032031c0b08ce3182a2fec0d68be50046125c1888c03181a15c4609834b09de0ba41318bdd0b022064063853d074e1b340eb938f17fe3154412838517ce089457c8a13033a2a0a1a5c0c719c62fec5f28023092e30342b88c1318122d6c1c286cd17fd0c461da8843273106b606381ad1812031c6718db11826303423f94c110ba219429f85f2835b031c24e8477062206b46014311818e2fdc24e853d09de0ba467e8be915e62fc41548b24835b031c0b08c1507b62dfc06394cd19c5031e1888ce302c21f7c23487d50696204439585f1102e031c40d84a11a35031e39585f1102e0fdc24a852510ea224c97487f1018e095c82781ff0e0d031e24a83e10fb61cac1fb852510ea224c97487f100be180c43b88ab0232007c2ba88cd018e154440588cb035a) (q (ReplayFast.packedGroup 6 0xd84416936480db01b4037ca9d005d01b6017806b07461c143ea406b805e01b4035858926f21eca035c06d00d6350a036c06b000e00bc037847108e611e4036884b0d72351a037c06b0a7e01bc42e883b10ca166c07c8c5b0152136a07cc02f0b124de4017858900de217441d8357231a0e04953881281530e041c681d11a9501be03580070a8214f429f94a1089e1134004854f06ce20fc43483d9071a04f4615881b20a6311a036c02f24ea30aa035c5410a7a14fc0368475070a01bc227844d000a01aa037c5410a7e2174430883b10660d7c1b08549188901b6003802f00da120423d8c3f0d7236ba036c06d29420894003406d90ba20ec2cd859d0f6631946d983a703a101ae004854b053e0d82003c06b000e056c5f6406b820a14fc0368b8700d601bc27784630a7e2e1c2a08b7706d247bc3c483e280df14fc5c3854116ee0da497c406b8a8201b45bb853f170e01ac0828509000e206401786930ede1dac054806f081204248db9073163a2bfc0a9852717260b5c39a88bb102a03e41148ace82a700bc40c8007020a14fc0368b8700de15045bb8409021202a45a9806b02a62fb45bf85390f220d0438a8757039e1b5c5c884d7187e045c6944109893613c4260879103b901be054806d020a001c40c802f0212126c2788b7f0a721e443a9812316a6150429f8b87000e20640378bed03ba110c17586d70c9e336c5c884eb09ae35e2084c06d059502a6036854116ee041440c84ef08060b2a036c06b020a001c40c806f17da00bc29f83dd07ea01a403680a902b226544708437021206b44bd40a997da01ac034806f07ea0414003815310320d14017853f02b2265422183811a760da41928c491ada13bc1df8b6f015226346e1857d0bb501ae003895f17da01bc00389d107ea15044e9853f13b204140a98819068a01ac470817708860c941c08d3b06d213bc6248d6d16de02a42bd417797da01bc1fa83dd000e15044e9853f13b2041440c802f086e272c0d681098c7e160c33486670c360cea082c007103201bc5f6810502b210dc08489d113960fcc17484450cce36ea084c10917d905662a089d316ee01a44c5410582b2001c40c84431a760ba408289d082b3001c5f6806f07ea2744084c1090232333a084c153184504160a98bed189204646de400782a614f4003810505d20dac5c5410582a6001c0a6802f0a7a160c3aa81050c5e1d142fb919506c5041640c8153000e00bc0a6875502b234ec221863f04ce19a42c1806f068a186c47982f318fa1afc36a81dd0e4612bc24384f90671001e0038d3b005e001c3a985830c0e14240ac806f17da1a4c08487730ede14f43b5810517162d9c2978bcf07ba126c39988c3113e05dc5e592950bc6195a0bbc53d0a7e2f04017858310322fb4133899700d6299430d88f306e605da082c02f000e2064294826b0ea60b42003c159103201bc00382a9020a14a4131818506b232ca0c2c159000e0aa4294806f030a2d4c1c28cca830b054c40c806f068a2fb41ee83f51b06312420184ef1ada2dbc0c28b5c855320640378bed0a7a2e2c5b383dd07ea06b66c184031ada06161c28db4800f054c037834517da00bc29e800717160fd41928c49262632640c2852d23da1d5c5d98b251a622dbc24682a919f10616a71853d0a7e2f04017852f09364be2003c159103210dc1c08509022601bc5f6802f0d261dcc3b7853f0a56001c1928b87171e2e4c1b481851b061e7c2b988a0830b2fb403780210a8214fc2bb85550c1a22844168b85030a355a003c52b0a52056440c843707021424089815317da01bc01085410a7e100c27781ad0aee0fd42aa8a67105a07dc3da8b85000e0d8461794a31abd06b60a9806f068a00bc34981090ee61dbc3b58c491ada2dbc0548bb71776195c44e873282b3054c40c806f068a2fb42a0853d174e05645bb843b07ea06b42778529173a34ec5b78c48835b206421d854116ee34ec17441598a7a15045d3815300de2fb45bb83dd067230cc2948b9d091a35e20a9c81900de2fb40d6815307ba0fd46c181591a7610ea0acc39b035a054c19c802f17da01bc1ee83f51b061d4c9868539068e056469d826282b3160c55389a706e619620a9c02f06ea1a0c1cd911f068e06b440c854116ee2dfc18e918f02a645ec9d8816902d60f7c20e815909820f521efc683223e1e249eb415982d615045bb802f083a13041b484fd16a61e943a68b9109ae34a20a9c347035a0c748c78b1d07362dfc05e802f0d261dbc0ac81530ed62e4c1ef802f06ea1a0c1cd911f015e15045bb8347020a0f8218ec02f06ea1a0c1cd911f015e15045bb834709e60c7429c83e192260a6218ec3750a822ddc057802f0d060e6c88f81ad10321d2c1f0831d07c7244c20e43e18f1210248f7437587360d1c0d680bd005e167c5bf83e107c61cfc28381690a822ddc264837508c10f8e05e81ad068e0e6c5bf83e10a822ddc2cf8819261614e438e851887c346dc58e802f0d261dbc0ac81530ed64c7c5748b9307bf0f844e8439b868e06b4017853f0952128c19c84ff0a021e040b49231170d0d1e0d6802f0a7a0d1c254836386722e2a1a3c3470a7a06b41928b8a868f14f45d9806f16ce0d1c5c540a7a09a029a19cc06f17da0f741f98d7c864b01bc5f683dd07ea34ec6c141ad864a06b4174854116ee) (ReplayFast.packedGroup 6 0x1c0c1d4814f0daa4a141e1853a8077005435780251b621e9435a86f305fe42f41e886b7155e436c1c58f2b1daa3bec774803b1e4e01b4037878b07d2532462e406f979a2b02036c24504a23b042258e48807723e428583f1058e2c72012cdb1198e187431283890c4634ec1c58db108862abc6638ed5002a241c86d8bcd12b5005604c801505fe36c425680250c3a34ec31289530716110c76a8f2d1e5229247744025804a005404c82ff1b6212b4557872502261d8c1368bef038a083c6ac8cb914fa042200ac06f007600540a0809900da05ca037c0150132480484a809700dd01b60cc855b0ab207cc6444015a40200540368043004901b6036809908860e2c0544015807601d417b82c5002a01b4296852b0426346ca1940758132287c13681990b0201be5f78cf480db00943d381d72402010c00d403b8076026401290db0e4a044c036806f0ec601d43c682f712de2fcc04484b504f902267678ee11c7e063475d406f807603e2036c03b01f202640128763227a0bdc0cc855b2362090406f82968077005404c8025007648043b1913d05ee01b43c681990ab632248d881990aae160409981270496010c2208427053a3ca476a8f2d1d823a34a12823080db48043b183cd024e086404588e68077009403780cf019601b464e81210076198431f861f22e222e41e9878f061501be0b280c880db1e9c012871f0132010c074843b099e12fa00ac015030601b401282ff024248240624015811201b404c802500de3274063821f044206a400a40c780da022403787630306043c56687108113060c036810323da0bdc0f5808902923e8c473406f80de031c0368121020a043e09380cb0f5a0862082c06d01f3009494780a6818f060c0368025141608840d4816b02e215a42a9814680df060c03685f9040e01bc92182b50432051a044c717174901d63d285d480db01d403687a7011101b603a80f90832031c036852d0e4a044c2118d1b020a4804084ce0d1e2e3ba477d8f2b1bba07f460c41059a9a4a3c63187ad0eba088207cc52b1ab203ae8af88c6818f14ac0128183018e04fc09480cb074a03143d681e30c96231c03040c7813201b462e4075804a0c4c0638db100ea29f2063c02500da010c221843b021e23fc5fe406d804a031c0218313056e04ec3a3875105fe14ac21d915f1006328447a84c500d9031e3a887590286050417b82ff0a5a14ac04c90a12442108c4638d1b1c1a2b3c054cf2d1c92095476a40a79ef2060c0a3816b097d02660e98024812f222c136406f80ae33fa036c2f701a6085c67f812f0eb501ae1988a1c804b0644012813d00d6009409e80cb05fe36c42568aaf03ee436c0898443087e0e0469d89130ec609b40d8820f193603ac06d8d590b720572035c02501960bfc6d884ad034e01ac48980e909a208640d8884111f501ae2118f2d1dd203c476a87010ece251a012c06d1b6201ac17f826d0eba1d8c0c19137095a436c64d82a5004a03b4181818309c6436c0cb84670ab647b40378279043e05141b2406f832e156c02083810fca025a012c183226e400c8fb82cf18aa0092036c06b05fe1d740c19137038a319c8019001041e065c2ac8901035d01ae17f8db1095a331c69d861d0c4a0e2c22189530629014e06d811080a307bc0e48802807719843bd80531a7617dc31f83c700a213bc48d8b2900ba197c3c4820b007616143c7806b088e104418b406ba782047a028c63f123600442fb8ffb00ba0f1c32f863d0f06140c7148d3b1b8a01ac31088f306ae0f9485b863f00a101ae2fb89ae80a717dc30f87590eaa132c31f863d0cbe23641e3891b00ba3fec59082910bd24f6c0088d8722e20f94028c78f22e24f3c6468b508077160c42840378a3a2d4a017cb6d12f6272c5978a570f3a1f340ab832c805b2db44e5851b16b9001e1bd8378800b11d47754003999600dc00180051025000e0038003005e1384002803b22110016002802d091a008c29f8160807700dc002802d091a008c0038d81041a0c446e140378d9a000e0018cb2805b0014001802f005a34cc2c4835724ea0e0424f82d8805b32bc002802f0b1200dc0378381296651ac3ea4005800600bc002802d103630ac6178589006f0e5c1ab402d81de00140168007006e0144092803b11cd0146002800700ee00de003802f009e0154028877d044640ec6a980372536014c69f80a719d500de29e853f0a022f02016c003050e00ba002c0051846001c01784a3015e00dc016813101a100de003802f015e46ac001804f122600742908037090a42146b3402d800e00b4028812500ed00b601784a30d06088c88f40058a7a14fc07c8c3b08ea01ac6238393005a136c0028ad310c501ae001834a805b14fc23a84db0a7a14fc431886910b620cc226854b069d000e00180f91845000e0168db100d6001c0368d9f0f6636cc1c3859d018e20f42388493108e02a400194e51b6a2444649406d805a150429f8385091a136c126819c805b36c4036806b000e00bc69f88171a96350c1c692a7107a211c016849b013234dca728c63190500b60368d4700da350c6d88d4b071a4a9c41e8847000e014c0358d3f00ee0414615802d120504160368d431b62352c1c692a7107e21a429f848909b503e609e80068153001c6d780991af1000e2a0853f0aee0f6c1da80031072))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c3bd90950cde01f4058922f264e465409b813d270e4c9c5f982c5079e43043b384b514c22ed45d08b431322026c5c141a7a33a0d0a0aac155034d067e2ad819e80130924004412187320482063c4a3018d06ae13789f080e307e403841a9858a26aa0d3c21b05f106960b181aa8347036c2d4419f8aca1a145d5419d885e28520cdca7103b628f2072c0e514bd06363118ae0830b10ec0094177887e004a0a1d18d028630e422e80130cde0e2c21190bf0ece212c5d4804307320a3491b841b0b4a00620b9c3d70885050e0b983a3231a004c0b98c390e02293c2c4884b29b60e649e784231752050a0b9d14d153a1c020b0cd6f1bc104fe2b9813e82bf2bac59882db13990576220815c8293052448b415d884e004a0a4c3e902920cc20adc1b50439006e3d5801a82b314e445341578aae158436a89b482a710945bf407580ea21f20a7cc7917a105363ce83210775052683186030631038e0718eec828f0534a544143882e0dc420d41078716004a071cecd0dde3bc206ac685020d02961518b2a8013201c3f78261038231bc00481a2807324745d4401381aa43a40098d1b01a9004e06a81bf02860e041cc81c900033c9401c8f2d01aa127c7918f090972000472480a5094a3c9c23880e31e5216247468c8b03b21714342883f0f6a097c430888708a2113c2a584e509ce06ec78b86e726261b4c2fe8f7f2522004c889414380723cb454e80d481c7463406acdb10002392477d80231a0a00e47968f251e5215cc2c5938f1daa04fc4e38e8c80731a4c01c80011b62407c0a1403980023924792848f1df6008c6d88f29179a1ba4102810f105e3b043db814702da3a3400c870e80033c946d88f2901e23b5406a916f037e072474680391df64b2c44387ef01c600040d1825f04c240ec76040e39e4a03c476a80d522de07247468db11e5200e477d92cb111a20d45e680e31e56155409e8ddc807303548b781c91d1a06fc0788ed51e4a00e426384ab241e3b041c080c71e12098452240d581e23b546d88f291e5a03541248ec1029216341ab80f11daa03546d88f291e5a09247608149029b010c87440d59e4a36c47948f2d0dd209ec06a40e39b623c940718f2d1e521ba49a08ee9198e15fc76a40e3a6824e4469d814d211a3d442638bcd1dd23b540718ec10da209145558aeb21fa0af20a6cd3b0dce0534794816508562cf20a6cf250dde3d4476a40c7815e1a0c06340038b26000a0a4ced50d263bec2b981471c9202b46978149070204f46ee8021069e20bc3db8aef1d1a072401886430322065c9a383ef123e1eb42ad80b503c2104403041499df6051c7248ed50ae6315409e8f251d1a3774010813e828f3b5434985af09a5051637585e082871c0418a413f872630a4905820482771044472413380821f8a098c7f31ba904be76c8f91182e0e547c240758d961c2434a879900ea22ba094cee71dc60f6c779412580e604f43ec40078816001a054c0a9003104861ab85572545046e77683931dc5043e33d824f285504267788eeb1d7a0c7c776410583ae19ba07ccf0511be3be206fc15f0d9d00e625580388193061c06d8c5e818f51fc00880d0818b36c40cb8d09003102ce0da8018816302c494781d7129a0a8c058d28f220a1eac3368a4f023602c4039928f0f564414336863f04b602cc561804101da0442059c7ab220a4a3c00d40b1a5ea428c0588663149e105403c40b18f56151204ccdef072637da041ca85010625ea043ca9f16a501be008807c8027004c03781a500261ad4342806f0db20bd412080b1052e065a037d29105ea4422009c75500261a142c586c322120bd49cf8c3c8027021c34280b3047a031c03785890e9a1d0429986c306ba090400980170132107c0628c8502c6172204cc685016608f4063806f010e1d343a08533215646349cf8098818b0e64371409987f209c412f85890032026422e838107323a3414a8f08810f1d3434280b3047a1d042c480c700de1b84138853306ba42ac839918d018a09040588013273e00441bf80f5030e10fc21181630602079487480431e4a200467d897b16d6021c59789690c6d031e2c486850166090406288ed06ae238c3a681cb047a02c4079804306a50316342858911b203148228ae0818b1d3433840b385ea413a054c19b0371026634286c306ae12ea041c08308f9025e00c8a24811b03a426140038006499a044c0030fd101d6001888080df1d343a081dc8077107c059401598ce314c25f40118022442400a402580620442008c025155e0bfc00a87250226060c01d801100de069c485814d041e319c8b193130e9648141b781af0c82192c1898423021101be17f8183002244dc01d801501b2162c0378075030600540a4852b0a5a481485c406f802a0bfc0c18011007601bc04481490a5a0ec2044c01505fe162c0c18011226e036403ac16b097e065a037c06f002a0bfc2c58183002244dc2b586830d0a065c3b4853680df005401282ff0402162c0c18011226e03642b2871303be18143b088ed078101b67218e4707b6394a008c025007600540679205027a032c06782ff002a083c8b78039246a004447380d903ea023409a8761018900460c180110a1a070a01dc0150d6a00ec15181968077005435780251b621e9435a86f3033e005435a86b70f4a36c4557803b1afe) (ReplayFast.packedGroup 6 0x4f40f2841d110a00e41aa40a7838618fc5d4841d014e00b40eb925d23de52a407d40a7814e2dec3ec40fb805a070c31f8ae1076e036c94581e90c021a7c00b838d0726076c7e140e78c7e00b40828a3881b736c400dc02d003502568c6808f805a19ba00bc95b01b60a240eb801724ba0a5a045cb6b01160a3c0ce408b8716107c00b810480fb005c0eb8d1e805b34ec00bc08b083e005c6638165011e08cc99880ff0c7e422c20d86730f4e1614267807d005a399c0d780e6805b331c0b2808b083e08cc99880ff002e18fc20d84cf2116023c33987a70b0a50941d591cb0c0e025407d802c812b158c0b380951bc503fe210808a81f7106c19f81ae805b05ac26781a5067e00e43f99069005a38aa047ccc70c460594045841f002e2304210863f083603ec04784cf067e00e40ac4095925e02540e28067039503ee045841f002e18fc11c908a8117186404540e79e221fcc6f0408b81ce18fc00b80fb083a022c0b58013086e199c66382ab099e0cfc01c807726b6251416881a70e022dfc07e851681f7039c00984370cce005c9ad8f1101ce004c21b85f7198e1dfc33486670c7e0ac40db40e79a76061201ec07d034a116200bd201268205943278cc70c46188469d861b06561dfc0d981bf002e230401e86dd036a080c0a3820d006603ec1be85612422039a07dc1b50dba0cac3278b4d03620af4073d3fd050a24a201ec1650366005c119861b1a76188466385ab007a464ca4488f30c7e039c5a684650379039e44180e701f641ca00bc6690cc2186c69d8621002e16ac01e919311e60db43458b4c802f19a4330861b1a761884019836d0f02005c2b0868b1fe9005e66381650406083469d80ff11e2186c33086210cd200cc1b68c950dba188c1ab9341036a1dfc19588f3002e07d407788e5015d005e4788033002e043411d80610576058c205800717521c8c99c8457064d07d666382a1036a34ec21d845b1362252c73589751b2209f40f941b3998e186c3bf9341065634ec310862302ca06cc00c8a31036a0b8c071416792ba25c44bf816712f107ce07e8ed883df0f1c2ac819683db14c43d4853883d7329412a82491c7907a64a88ece83cb03bc0788411080e0b0a0f1c701024d078629c85ce83bf07a402a8df283bb1afc9fe8681057d076e4ef80870a3a1354528406980d22dfa0ecd20b0b79070e21d81c283a334ec03f41cf8b2e12da0e5ca4b14b6472452a41c5937a273c8e489c88237046c7784015804a005202bc05700be1072017c037005d070e2108012815f429c11780d1015e001a0e0c019146106ce9a98af7232606cc83941bb979a1c040dbc76716d5029e01280a6836b009462e41b1a15242ac9c48c4c81f34e3c14d85571615024607c8090835f53d420d803901f905fe29c813b1cc9041e2a180130716010c146854308460e7c91b84490a8d03e62dd80f8811318c404440e5804a2e32002ceed000a3b8a049c1a3036d007e00f8173020d014678886e4803f01441c0801f027a08241008e550086065c874804124b645642b6855b052610543bb8b17003a3b2c0508f072866032c89d401f870201447a48db101ca010c0cb8c9721d203148e8855b146203740788de91e0e50cc1fa8567106e1f7400f8ef505da024a072c0510086065c0c3829301ee03242ad8329015a445200fce55003e045c06180c102fe028411f8eca80a342541e787011e921d9c07290bf05fa290c009807d0322413c21f8de91e0e01441fa8ce714bd01ee03d81ad8e0228c20bbc6930dda15fa0bac70d059903963dd80e482cf466443684ec816706fc059411181b20104561811082af102c21e4141887e50642214135802e3582093c01901bb1d9c51840cf84ae38f2065c17f13f9026e211817680ff110c0834025824e026c03f80cb019e060c8828197027a4d1c8b785570ab203c47b08025026a036c33a80dd0e0200641f585b91db100960ab807f220a009400c814082af049c03f83ef01e200948a0809b1ec245bc9a3813d220a43a450b87010b71009603f81970aae032c33a88dd004905068b790e9019e323450d4135828204d410787ad035d049e03f934701360bcc093813d041d049e04d81030196060c0f383a48137064403fc0f1019e01fc0ba81571ec246e4065818324020664827855b02ce049c17783a5191204f402181c904321d7c8a0809a82cf496c03f4157992e01fe03f81d7019e1b6c0ab8a4f035a499406580cf0306010c01f80e9250204f447e88e70222059c208875f070607b20d6c1d700fe033c0ab86db002210343bf88d480ff06b402180cf03ae004401f84d10196244c03f837706aa3c420d6c043019e004401f84d10196244c03f837723c603f436089411e7901fe03f86c1035a25044ad8ee0835b0a1476c9021035a2ee45ce898d282210a47ca41ad89ae2eb45ea899b08521efa0cdc2851db1026e360801307d22bfc85f843110f60a04770407b9f420b9c76c405387220f9c72c404f80fa48bc827809b212a04f4008819922124a3c2ad9461076e353497a91f900f22e8c027807b00a60fb203dc07b059209040948ea113fa066a09bcf031c863c1c74584b11d7d026e827863b212a01f4008809b135e19ba04dd1090f06026c32093d500fa48f400891dd212a04f405882c91c823bc477a8b27079e3b3204dd28f0c7e)) (q (ReplayFast.packedGroup 6 0x256c13982770822247a03ecdb101e22f34788802b02ad019e76c8ee11d9e122c881405f81e236c40a38173037501160a3802501e2496c01f800503ae1c043b389890e4a017c0df804500ce3b647708ecf00df246476e406795d6057c1298f0729023d1a022c1d701e204f4022405f8822247c1344045861e31c40bb8c76800b051c771813d1bae008477680f11d9a31547448045037e075c77880e30b2e04fc2c880050766348a01cc8bf105a0fd40108573066a062c0fd8d130b6e16c401c401b866a1fac2b340159b620054021801a806f00b4a3080a8803700b4037820915c245bc3ae401783ae023c20f808700be0c6c348801712f6060419188211152208c4588b6b03ae00dc0088b6d00ce142403e81f700362b1416e869d0eda35940a690e70d824f345b3407d806e0044033850916da021c02f831b0d22005c4bd8181064620844548b6b14ae0b84562869d0c5218445a9406796da00dc043805f06361a4400b897b03020c8c411880d16d6075c0168ac524ba0b7434e825d04b202f4113806700c617747bc940b0c7210e2033c08700be0c6c348801712f606045eb8322806f272c0468037011a1424043805f06361a4400b897b03020c8c411880d03ae00b403e8083023a019c08c8a57031a2b149f08c9c811b021c02f831b0d22005c4bd81810646209c56282db0fa62d4a00dcac514ae2dac17982ff1636006c5b64087a3722cba03acf050e5a3c1a02fc5d903ae015e016925c8073194401c40539c7239441188e3c809f4e1c104813d209e4c9c5f9928f245e024465e403d9ca62c9c7a440398c1201d2019c65500a500ae0eb802f005600e40a183ac805700b40eb925d020a048c01581c328c200bc01f80090a7214d4230876501b2007447289e3077e02ec9f794a90bf500be8dc8009005a3eac06d81c3005e00f401992a30242155c0828403009e26c4043812921e20cc2027c0db033500f60eb802d15c100ce0e1802d0066100c0824033807e002401985390a6a11848e08781236500cea5480db007e46e4004803313a2075c01e802d28c23b6c5158512807b075c016801728c228ac2888f011e6e0e4c79f4033805e036c8dc802d1712221409e90ef00ad00be0e4850e801300bc02180db005e075c02191b9007a013c7d5805f0066002446b81c3007e009425e840b0806035c06c8ab718ba07fc0804033805a00ca027c03d005e46e402181d7005a036c00b810508ba3c4201ec02f03ae023c017803f004a00f402180db08ba23f40c1802d17525154069403d804a24ec017804301b6002401f8ed9007a1fe2017c183011a040c10a8045009e00bc0168095074614eca2a802d00aa1ef204ac04f005e00b404a81df0a750236046811f004a1f62046c08d0306009407a91610ce90236027802f005a14ec046809503bd023602f8ae3074e004400c89f8809f00b402780db0bae4974a39404f830600948c28098805f00bc02f8099009e01043d585d705ca151c50e405f830600948c2404f805e036c1eb8a04805f2b8c0c18025032200bc801804f008223f45d4877d0ee20bfc2e8404f8306009406d80df1752034a017c1250321006e34e8174802b00b437f4009805a07dc02f800922121a92004c08d005e002400a804f18aa017c0fb802d221242bc749876701ce3b1c1308b0c8013315402f93970036049c00d802f2372005c01f80e1272e00540278c5500be07dc04780e70012009407480ef1212016c0578f1080132ea483584010011039e1578198801300b4a54856f286631fc198813706a20e4c4168f3d1d86002474840e180364e5c00a804f18aa017c01781f7005a039c37581c1237249747f480e1004a13a418084830d35039e9cb804f005a339a070cce7164e2b62053c02d0d4902661eb85b88037017c00d408d98aa017c01689a8802b52a4195805f005e07dc00a802522121c0400b80990235005602781f7011a00540c8408d811a4e5c04cc32b00be07dc0168a9705bd02360fb91092952013c62a805f005e00b4327856f00323b8c7788e89032a31fc7358ef50b2e0d4437581d8809f07dc0274057896a2fcc13e4033a9b60a12017c1f7005e00b4019803f00ae070c06d922f264e039c76c803d08ba2e24043405783ee029a019c1f7005e04ac053402f811a07dc01680db0066061c76c8057005e017c04c845d0cdd026676c8099025e053c9548df105d5017e0fb909480af00cc0b181c30c7e023420d845d1b6207dc76881308067070c31f805f006603ec02b880e8067036c0fb803280bf036c0fb805f006700cc76c405f81b607dc01680fb0e760484951855f01c205a40b880d901a6017c6f840e1a03607c2069c223010e3b62046c14f028e009471f81f7005a0f5c0538dd51dbe3b3c008910926d23b840b78eba805f44c401980fb005e04c45d480df005a1f6414c805f010e04846f8402f81f600cc5d4802f0fb2017c80481c2805f023407d81d701a6023c016841f08ba00bc03e84011be2021a069c0fb01c247bc29b878900ae070a046c03f03ae00cc5d4802d01fa116437b8fab03ae00b4047841f15c200ba019c02d004a03a4077808d01fe00cc89881d701f6034c02d8903015e2d8c07e40ff811a064407780e9007e03ec069805b0a6e04d407e40fb805a2f42053c02d009e301201cc1c30c7e00b4082803f014e) (ReplayFast.packedGroup 6 0x4bac1c0835b0455015e1048201005a00f40fb820d22de00fc02280150e5a015c46283e7002601741ed802300c601cc29a406380ee044c096813900de3c6405c83a480bb01542ff928b247a14a409c8bdd21720bc418185651192090a02bc0090aa202541154045827a12d201fc209007e4414778403fa1d216bc1048eed1aca3bd409e8e41005a11c408d8ee30046178400c816d09a63b3201ec20d002a45bc01684710402082409e81f721d2065c88283330ab228b401d84b3096a003462b92a500460e4c102882d20ba00f477a8d65021e3af201ec03d1d5a3b2c9d08f20807b0e4c1d7403b93fa032c0678eca806f390c71d857706924224358402d814a00ec1008209041a00b401e87630eba09b468d928b255a2dfc094838f006d00f601d820d041207840168bba8077083400a813d0022346ca198009176e33cc5bf403783da2ac2016cd1b027a50ca010c4072755005601b800101e204f41c08edf1bce051c7828021002a00b401881c901de45bc2d08f3b1e9200ec2bc86ed050620cc44c845f1d9202b40c883ef046e190c3d681aa805b3cec0048e95028e00dc09e8de71e0a00840788edf007604fc016403b828e3c1401b847509163ccc0638f48802b00dc09e8de7028e3c1401080f11dbe00041c083a71e763d14377803b1d2a00640e7813f0662005448b403b828e00041d38f4517c200dc0788edf1e761bbc1ce8f13027a379c7828021070200c40e48a2f22de3d24245828310662264434845f14a63b2479980e5093a0ecc40440379e76002408380370002010c1c081471e0a394c0528023091a3d14102882f0f6e3d2403d86e90a2a4e3c3878ec916263a5201bc0010702051c7828e53006e36c400c8f5102da3d2428a8ec8806f00240838edf1e8a0294380803c805b041c7a24015891611d47a48b9b1e6500266d8808f00020e8c0048015005a0cc4000803f00be00ec0208045010e00dc50e404587ae2cdc000805f007e1eac5bb898317222874042828f00c5002603c8009271e15641e5805d0131002602f81ef008a051c02f800122de00241eb8041079236c4041808f00ae029c1ce91ef01021e9c0458037002d0206020817f0b72140c8d883b3096a11aa022c14700be00048b780a900820f246d8800100be01040049063005a020c02284ef02fe1cdc3d3808b112a00dc5124045800201040408015005a193c28183b319a20b54022408183ee017c0c84079807e0002031cb910c6e260a015c0810139005600080150162024200acdb1005600243f083d70056002400a8063027a037c945880501060b04282851127fa3bba031c08f0056002400a83a300ee4bac29c8805027a14d499b83d70012005402f93fd07fe018c8a085b91d99018e02f8c0f2246024a015c03f0702005402f827b082a36c401583a3034201dc09e80790226104c08880872352071c031801904ca45bc4e2868e80c7104c00a806300be28744b28a2313da0b4c50488b7146502be1c080008153051c76740a59eaa000204fcbdf1155026602c8446812b0e0403f40918bae023a046c05f032d022e0168d1e810f00b48b24083805a518203ec24f0f5d01be2ba89c080cf06fc062403b80a200ea02fc0430001014e380876704d1014601681d0807f10dc015cdb1011d001e72883fd1c99001601180c120e220cc0bc88b31e8900066d8805100a60004527807f005a4992000c00500a2001c02f910918ba162c029803f24b6037c6d88c550002504c3608f7f146a4fbc2388b1906fa07740844001828e00ac0028051000e017c8848c5d0b16014c01f925b1752037c62a8db100320574033806f000215740cf814a8003256c76681f3035223a44aa89bf05721d2c19e838b08860002037d38908b6256c4698ecd01aa06a2033c147005636c4219402b80a6014402f802b2211017e0038051000a36c465a405380a231546d8801915c6005a028cc551b6200640038005198e074c7a8938f203e03cc02891311656156c11a805307ae0cbc86c801f0ef20a2c8f7846e80a7006402f82a4800f001c6d880510e02027c5718a4f24ca01fa028cc55003200140e98f51271e407c07980ed014a44c42ad823528d2014a003c00518aa001c1e781d31ea24e3c6d8901f01e644c4595855b003208d402f82a505da0bec028405fa3c6014e346846f1e222842022cecf1d3e51546898ede805f1d9c0178ed91c7e3b3c76e8ebb1dc20e4c087402fa86604dc01780231c9a3954728839300a500be00c802f1ca23a4c79c8f47103e3b1a017c02f027e0e4c0a28e96805f39347488ec309623cf2003cc551b62006403f808f002e11740034017a2de0372003c017005e3c42002c07f000a36c49a080f124ba4cc40039109005645ba003c05f000b36c403380f124b600940748045018e131c8b7803f000a4ff45638483179a3c44003821880cf36c4078925b004a01148b7803f000a019c47487170fc60e3c15f805b01c9019e263807c808b315400c80f1008a1d9c0d6405f81e204f40748c55268236c400c87670e0228c40a3805f00ce1c9403e801716d225f459887a301063b647708ecf28aa01ba041cb31004a27344ad947d01162f6417a8a5880fb2f34788802f0885019e02f80f11b621d9c62a80190e0228c40a3803f2682009409e80e906120c140c781ff054e1f8c10c806700fa))) (q (q (ReplayFast.packedGroup 5 0x74c019800d028e11b43c085d30b962bac1fd800f069d00de63f847100a20e04089840f00520cc463687c70f9641c441b80c3069a0fea019c1d3192e03dc0338a30805700b4028820e805301640a8401b8b6a00f2009c01b0025009e98980ea801300245db401f8012007a011c0090281006e00484228017051c6f08de9091e05846f280bd1bb231fc19a8205072620b4419882f021e22643db8dd30016377c3938de500321c3c6e8400b9bc219e4374929d25da114c6e98dd500a2005427b816d1ba1001632a80148007051c6d88003143e3bd46638027002a3d1c72a8f07004615cc6f487310ace07f408b8831170a01c4005804700963ab4790860303260012001c00300a20052001c003044e00a416281471e0e36c47a385731caa013c75685ef0c0e3c1c0118de919ce1cc4015804920aa18545c2870d023249444fd90fa800700a4756818b028e3c1c6d88f470ae639540118ecb048e3b8466380150bde00cc0fb802d1bd21cc4015804920aa18541168b850f36194400d8119000500ce0148ead1caa3b2c1238ee1198e00542f781471e0e36c47a38573004600cc6f48ce70e6200ac0249055054e2e143928113060d00ce72a824703423b82015cf07004637a439890eb017e1f22014ce5500523b2c1238e2f1dc100a60ff80e6801f20b482e803e800f00dc00c80070ece1b9c6768045203e003c013c02d079d003e1fd8ecb0146014400a842d0e62074c00480231e7a50cc10288370fba014400a803319be009c00782ac804f008c060400f80460cd40c4817d022a01940078027005600a40444045849e0f1201fc16d0c8638bc108927d1d5a05bc74e403d9b1a07343b340379d220cdc74b402d806e082402f916f04020044956838f25d600b495692eb027a065c88285570ab606e41208019007627b2016c037005a08045d188eb283900de02f916f005a082409e803d006e287c8748001082a33146ba4037a1d245bc01e803f041a005401684710402082409e81f7008a3954721872d006e01b41f883e700ae393a01bc0af006d01168b7803d041a005401682010412011402a8f070012008c2388063116620b441c8ead0bde0174790804d07720fe404d405d80120174218801280c70f6c1f38f2100af01740094055807a083400a916f007e1cb403c805703ee0824100802d00de01cc02a804500c614d2037c077022601ba03cc1d502da00644f7406f88e23b3c037809f0d4d01be3768efe80c700247518ef9009a00542f7872d0aea139499b89150f1610fc1fc83bd1092226483f90ab1df9015e004820d002a45bc01e803f0e5a0824100802d008a015c294933700fe) (ReplayFast.packedGroup 4 0x65c0a380510ade11c40168381014231fc01d800d22763b8c7838ebf00ea01f2007c1470eea33140038d7503ce0902003c471005a051c028802b000e33146d8800f271e03c40e9816d0566156c1ff8d750032042c153829b002a0034518800b00263c0c8758eaa801f001c0a3802d00a2003c3ba80b5028e36c46628043175235d40f180610c8617ec013400f800e36c40a38cc5005a010c02088e5027602341f78a190aae23740f14007801e001c6d88701002e010c0f140179b6207240188033019a005c3d68ba3004602ca007c0070052072401880331752003a014c3810052051c6d8802e80670724049402983d6000a011c7890f89003e110815b0f1246c2003c02b08e200b40fb814700a20e0413d938f03aa03c42368559001e001c00a800d0016351401b8013061a0a9c182801f0dd23bfc01c8ea88027005459c86e91d5a43ac78340078dce03cc076814701e212d49c7855b0ab2074c0ea802d05f61d443a382a50966014400380b708de008ca0c8012800f05ec0aa80290032001c3e8400f805603cc0768041028e03c425a938f0ab615640e981d508da11c401681f700a20e040198015001a002c63f8037001e00f43a8803f02f60554014801900d500fe2598c1b016e11bc1989479172100f618281330c25003e0ea938f01e2)) (q (ReplayFast.packedGroup 3 0x3c003801f05f6010c64b80c90025005e0ff800f000e00b40a38051008650cc00b80ed01e605245bf40179b622b8c65a400f800e0394078800f03fe36c4029400f81e203bc0128043000e039401681f7028e01441078db101a2065c1178ae30ade02ac2ab800f002e007439280210346084400a85e70ece0cc430b8aeb111e41744568e9d1d3e09247564021806a078a00ec6130f0209d40f14017917a03dc00f801380ce0a2a007c043032e15640128d2b1b6203bc0a3800f22be0f2a007c22f01a20c9c01083a0800f001c007804100b5003e00381ff001e36c40208053002609fc00e4013800e07fc0078db10086) (q (ReplayFast.packedGroup 2 0x1441c0801d2866065c0168db1001a002c002801912c627ac00186a1002201a44d14005802a002413d81470c8605b48af8d45000a194c00d8b4313221a645d0401d828e001c0078db10026010c0cb80170702078c32194330ece00348af800902a62bac5a189911742000c12a8c2c802700b40288017041e) (ReplayFast.packedGroup 1 0x47aa894f001e001c0a38db10086000c57180f92866025a001c0430026005c0078007028e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29700 : (runProg 6 (evenMask 217) (s29700,get4 s29700 0) p29700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h68 h72 h76 h82 h88 h90 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29700 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,Z7813,(R u1 Z3 1)⟩,⟨(R u82 Z1108 82),(R (R Z5254 u48 48) u112 112),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2001,Z6068,Z2001,Z2001⟩,⟨(R u113 Z2744 113),Z6993,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3769,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1398,Z5466,Z1398,Z1398⟩,⟨Z2145,Z6310,Z2145,Z2145⟩,⟨(R u113 Z2943 113),Z7159,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4432,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1547 u90 90),(R Z5622 u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2343,Z6439,Z2343,Z2343⟩,⟨(R Z3121 u108 108),(R (R Z7527 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4869 u72 72) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1818,(R Z5799 u102 102),Z1818,Z1818⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6619,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3253 127),(R Z7647 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,Z7852,(R u1 Z42 1)⟩,⟨(R Z1179 u88 88),(R Z5284 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2031,(R (R Z6114 u24 24) u88 88),Z2031,Z2031⟩,⟨Z2792,Z7018,Z2792,Z2792⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨(R u76 Z1439 76),(R Z5514 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2171,(R (R Z6352 u24 24) u88 88),Z2171,Z2171⟩,⟨Z2984,(R (R Z7400 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z694,Z4584,Z694,Z694⟩,⟨(R Z1630 u24 24),Z5692,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2370 u48 48),Z6503,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3166 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z940,Z5062,Z940,Z940⟩,⟨Z1856,Z5821,Z1856,Z1856⟩,⟨(R u113 Z2624 113),(R Z6656 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3271 63),Z7685,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3649,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5339 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z6152 u108 108),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R u127 Z2841 127),(R (R Z7084 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z481 u12 12),Z3876,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1497,(R (R Z5542 u90 90) u102 102),Z1497,Z1497⟩,⟨Z2229,(R (R Z6378 u24 24) u88 88),Z2229,Z2229⟩,⟨(R Z3014 u90 90),(R (R Z7494 u24 24) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z716,Z4668,Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5735,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6548,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,(R (R Z7562 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z979,Z5141,Z979,Z979⟩,⟨Z1912,(R (R Z5853 u48 48) u112 112),Z1912,Z1912⟩,⟨Z2671,Z6700,Z2671,Z2671⟩,⟨Z3328,(R Z7736 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z244,Z3703,Z244,Z244⟩,⟨Z1343,Z5401,Z1343,Z1343⟩,⟨Z2121,Z6268,Z2121,Z2121⟩,⟨Z2888,(R Z7102 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4240 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1515,(R Z5571 u90 90),Z1515,Z1515⟩,⟨(R (R Z2267 u12 12) u48 48),(R (R Z6398 u24 24) u88 88),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u127 Z3062 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4775 u72 72) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1787,Z5772,Z1787,Z1787⟩,⟨(R u113 Z2531 113),Z6580,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3227,Z7617,Z3227,Z3227⟩⟩,⟨⟨Z1051,(R (R Z5189 u48 48) u112 112),Z1051,Z1051⟩,⟨Z1933,Z5943,Z1933,Z1933⟩,⟨Z2695,(R (R (R Z6954 u24 24) u88 88) u108 108),Z2695,Z2695⟩,⟨Z3455,(R Z7759 u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3560,(R Z7833 u108 108),(R u1 Z9 1)⟩,⟨(R u82 Z1119 82),(R (R Z5264 u48 48) u112 112),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2009,Z6079,Z2009,Z2009⟩,⟨Z2755,Z6997,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z340 79),Z3794,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1405,(R (R (R Z5477 u48 48) u102 102) u112 112),Z1405,Z1405⟩,⟨Z2149,Z6320,Z2149,Z2149⟩,⟨(R u113 Z2953 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z657 79),Z4468,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1552 u90 90),(R (R Z5643 u48 48) u112 112),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2348,Z6450,Z2348,Z2348⟩,⟨(R u63 Z3125 63),(R (R Z7532 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4876 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1823,(R Z5805 u102 102),Z1823,Z1823⟩,⟨(R u113 Z2575 113),Z6631,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3257 127),Z7651,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1236,Z5296,Z1236,Z1236⟩,⟨Z2037,Z6127,Z2037,Z2037⟩,⟨Z2801,Z7026,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R Z5521 u90 90),Z1452,Z1452⟩,⟨Z2181,(R (R Z6359 u24 24) u88 88),Z2181,Z2181⟩,⟨Z2989,(R (R (R Z7406 u24 24) u88 88) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z704,(R Z4604 u102 102),Z704,Z704⟩,⟨(R Z1653 u88 88),(R (R Z5704 u48 48) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2381,(R Z6515 u108 108),Z2381,Z2381⟩,⟨Z3191,(R (R Z7549 u24 24) u88 88),Z3191,Z3191⟩⟩,⟨⟨Z949,(R (R Z5084 u48 48) u112 112),Z949,Z949⟩,⟨(R Z1865 u108 108),Z5830,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2635 113),Z6667,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3294 127),(R Z7692 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3666,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1292,Z5362,Z1292,Z1292⟩,⟨Z2095,Z6163,Z2095,Z2095⟩,⟨(R u127 Z2850 127),(R (R Z7088 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z485 u12 12),Z3880,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1502,(R (R Z5551 u90 90) u102 102),Z1502,Z1502⟩,⟨(R Z2237 u108 108),(R (R (R Z6382 u24 24) u88 88) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,(R (R Z7499 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z720,Z4692,Z720,Z720⟩,⟨Z1733,(R (R Z5743 u48 48) u112 112),Z1733,Z1733⟩,⟨(R u49 Z2509 49),Z6556,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3214,(R (R Z7566 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u82 (R u68 Z999 68) 82),Z5152,(R u82 (R u68 Z999 68) 82),(R u82 (R u68 Z999 68) 82)⟩,⟨(R Z1919 u102 102),(R (R Z5859 u48 48) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2679,(R (R Z6887 u24 24) u88 88),Z2679,Z2679⟩,⟨Z3378,Z7741,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z262,Z3729,Z262,Z262⟩,⟨Z1371,(R (R Z5413 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2131,Z6279,Z2131,Z2131⟩,⟨Z2899,Z7107,Z2899,Z2899⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4312,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1519,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1519,Z1519⟩,⟨Z2313,Z6410,Z2313,Z2313⟩,⟨Z3085,(R (R Z7515 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4795 u48 48) u72 72) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1796,(R (R Z5783 u48 48) u112 112),Z1796,Z1796⟩,⟨(R u113 Z2537 113),Z6588,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3234 63),Z7629,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z1058,(R (R Z5226 u90 90) u102 102),Z1058,Z1058⟩,⟨Z1937,Z6043,Z1937,Z1937⟩,⟨Z2699,(R (R Z6958 u24 24) u88 88),Z2699,Z2699⟩,⟨Z3464,Z7764,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7841,(R u65 Z24 65)⟩,⟨Z1129,Z5270,Z1129,Z1129⟩,⟨Z2019,Z6087,Z2019,Z2019⟩,⟨Z2773,Z7001,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z346 79),Z3813,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1425,Z5492,Z1425,Z1425⟩,⟨Z2153,Z6328,Z2153,Z2153⟩,⟨Z2961,(R (R (R Z7315 u24 24) u88 88) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z669,Z4496,Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5654 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2356,Z6463,Z2356,Z2356⟩,⟨(R u127 Z3151 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R Z4887 u72 72),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90)⟩,⟨Z1830,(R (R (R Z5812 u48 48) u102 102) u112 112),Z1830,Z1830⟩,⟨(R u49 Z2595 49),Z6639,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3261 127),Z7670,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1259,(R (R Z5308 u48 48) u112 112),Z1259,Z1259⟩,⟨Z2046,Z6136,Z2046,Z2046⟩,⟨(R Z2805 u102 102),Z7031,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3860,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1479,Z1479⟩,⟨(R Z2185 u108 108),(R (R Z6364 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2994,Z7450,Z2994,Z2994⟩⟩,⟨⟨Z708,(R Z4620 u102 102),Z708,Z708⟩,⟨(R Z1657 u88 88),Z5715,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6527,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3197,(R (R Z7554 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z960,(R (R (R Z5111 u48 48) u90 90) u112 112),Z960,Z960⟩,⟨Z1879,(R (R Z5839 u48 48) u112 112),Z1879,Z1879⟩,⟨Z2652,(R Z6676 u108 108),Z2652,Z2652⟩,⟨(R Z3316 u112 112),Z7702,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3686,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1300,Z5372,Z1300,Z1300⟩,⟨Z2107,(R (R Z6238 u24 24) u88 88),Z2107,Z2107⟩,⟨Z2860,(R (R Z7092 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z3886,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨Z1506,(R (R Z5556 u90 90) u102 102),Z1506,Z1506⟩,⟨Z2244,(R (R Z6388 u24 24) u88 88),Z2244,Z2244⟩,⟨(R u63 Z3037 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4712 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1737,(R Z5754 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2518 49),Z6564,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3219,Z7598,Z3219,Z3219⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5161 u48 48) u102 102) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1925,(R (R Z5869 u48 48) u112 112),Z1925,Z1925⟩,⟨Z2685,(R (R Z6918 u24 24) u88 88),Z2685,Z2685⟩,⟨Z3395,Z7746,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z272,Z3742,Z272,Z272⟩,⟨Z1382,(R (R Z5422 u90 90) u102 102),Z1382,Z1382⟩,⟨Z2136,Z6292,Z2136,Z2136⟩,⟨(R Z2909 u88 88),Z7129,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4384 u90 90),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1530,Z5598,Z1530,Z1530⟩,⟨Z2327,Z6416,Z2327,Z2327⟩,⟨Z3093,(R (R Z7519 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z751 79),(R Z4849 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1800,(R Z5789 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2543 49),Z6600,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3242 63),Z7637,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z1072 u81 81),Z5236,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1941,Z6051,Z1941,Z1941⟩,⟨(R u49 Z2719 49),Z6974,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,Z7768,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3593,(R Z7847 u108 108),(R u65 Z30 65)⟩,⟨Z1171,Z5276,Z1171,Z1171⟩,⟨Z2027,Z6098,Z2027,Z2027⟩,⟨Z2781,(R Z7011 u108 108),Z2781,Z2781⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z3823,(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1429,Z5508,Z1429,Z1429⟩,⟨Z2167,Z6343,Z2167,Z2167⟩,⟨Z2976,Z7332,Z2976,Z2976⟩⟩,⟨⟨Z689,Z4512,Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5662,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2366,Z6488,Z2366,Z2366⟩,⟨(R u127 Z3162 127),(R (R Z7540 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),(R (R (R Z4898 u48 48) u72 72) u112 112),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90)⟩,⟨(R u68 Z1848 68),Z5817,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2610 49),Z6648,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3265 63),Z7677,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1280,(R Z5328 u90 90),Z1280,Z1280⟩,⟨(R (R Z2077 u102 102) u112 112),Z6144,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u63 Z2826 63),(R (R Z7054 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3868,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,(R (R Z5533 u90 90) u102 102),Z1491,Z1491⟩,⟨Z2191,(R (R Z6372 u24 24) u88 88),Z2191,Z2191⟩,⟨Z3005,(R Z7482 u108 108),Z3005,Z3005⟩⟩,⟨⟨Z712,Z4644,Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5723 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6540,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3202,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R Z966 u81 81),(R (R Z5134 u48 48) u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1894,(R (R Z5848 u48 48) u112 112),Z1894,Z1894⟩,⟨Z2667,(R Z6688 u108 108),Z2667,Z2667⟩,⟨Z3324,(R Z7724 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3692,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1310 u18 18),Z5380,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2112,Z6252,Z2112,Z2112⟩,⟨(R Z2881 u24 24),Z7098,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4152,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1511,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1511,Z1511⟩,⟨(R Z2263 u48 48),(R (R Z6394 u24 24) u88 88),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3051 127),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4731,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1763 u66 66) u102 102),Z5768,(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u113 Z2526 113),Z6572,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3223,Z7612,Z3223,Z3223⟩⟩,⟨⟨Z1023,(R (R Z5179 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1929,Z5883,Z1929,Z1929⟩,⟨Z2691,(R (R Z6949 u24 24) u88 88),Z2691,Z2691⟩,⟨Z3417,(R Z7754 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),Z3756,(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨Z1393,Z5440,Z1393,Z1393⟩,⟨Z2140,Z6300,Z2140,Z2140⟩,⟨(R u49 Z2920 49),Z7135,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4408 u48 48) u90 90) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1540,Z5612,Z1540,Z1540⟩,⟨Z2338,(R Z6431 u108 108),Z2338,Z2338⟩,⟨Z3115,(R (R Z7523 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z755 79),(R Z4863 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1813,(R Z5793 u102 102),Z1813,Z1813⟩,⟨(R u49 Z2549 49),(R Z6611 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3249 127),Z7643,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z1085,(R (R Z5243 u48 48) u112 112),Z1085,Z1085⟩,⟨Z1977,Z6062,Z1977,Z1977⟩,⟨(R u113 Z2733 113),Z6980,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3517,Z7799,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,Z7816,(R u1 Z4 1)⟩,⟨(R u82 Z1109 82),Z5258,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2004,Z6071,Z2004,Z2004⟩,⟨(R u113 Z2745 113),Z6994,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3773,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1399,Z5468,Z1399,Z1399⟩,⟨Z2146,Z6311,Z2146,Z2146⟩,⟨(R u113 Z2946 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4436 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1548 u90 90),(R Z5623 u102 102),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2344,Z6443,Z2344,Z2344⟩,⟨(R Z3122 u108 108),(R (R Z7528 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R (R Z4872 u48 48) u72 72) u102 102) u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1819,(R Z5800 u102 102),Z1819,Z1819⟩,⟨(R u113 Z2572 113),Z6623,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3254 127),Z7648,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1180 u88 88),(R (R Z5288 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2033,(R (R Z6115 u24 24) u88 88),Z2033,Z2033⟩,⟨Z2794,Z7020,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z414 1),Z3832,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1440 76),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2172,(R (R Z6354 u24 24) u88 88),Z2172,Z2172⟩,⟨Z2986,(R (R Z7401 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z695,(R Z4592 u102 102),Z695,Z695⟩,⟨(R Z1631 u24 24),(R (R Z5694 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2371 u48 48),Z6504,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3175,(R (R Z7546 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z941,Z5066,Z941,Z941⟩,⟨(R u68 Z1857 68),(R (R Z5824 u48 48) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2632 113),Z6659,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3273 63),Z7687,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3661,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R Z1287 u81 81),Z5341,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),Z6155,(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u127 Z2846 127),(R (R Z7085 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z482 u12 12),Z3877,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1499,(R Z5544 u90 90),Z1499,Z1499⟩,⟨Z2231,(R (R Z6379 u24 24) u88 88),Z2231,Z2231⟩,⟨(R Z3015 u90 90),(R (R (R Z7496 u24 24) u88 88) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z717,Z4672,Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5736,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6551 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3211,(R (R Z7563 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z991 u4 4) u18 18) u24 24),(R (R Z5144 u48 48) u112 112),(R (R (R Z991 u4 4) u18 18) u24 24),(R (R (R Z991 u4 4) u18 18) u24 24)⟩,⟨Z1913,Z5855,Z1913,Z1913⟩,⟨Z2672,Z6703,Z2672,Z2672⟩,⟨Z3372,Z7737,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z247,Z3725,Z247,Z247⟩,⟨Z1364,(R (R Z5404 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2122,Z6272,Z2122,Z2122⟩,⟨Z2891,Z7103,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z555 79),Z4252,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,(R Z5572 u90 90),Z1516,Z1516⟩,⟨(R (R Z2268 u12 12) u48 48),(R (R Z6399 u24 24) u88 88),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R u127 Z3063 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4777 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,Z5773,Z1788,Z1788⟩,⟨(R u113 Z2532 113),(R Z6583 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3228,Z7619,Z3228,Z3228⟩⟩,⟨⟨Z1052,Z5192,Z1052,Z1052⟩,⟨Z1934,Z5947,Z1934,Z1934⟩,⟨Z2696,(R (R Z6955 u24 24) u88 88),Z2696,Z2696⟩,⟨Z3456,(R Z7761 u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R Z7834 u108 108),(R u1 Z12 1)⟩,⟨(R u82 Z1120 82),Z5266,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2010,Z6080,Z2010,Z2010⟩,⟨Z2767,Z6998,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z341 79),Z3797,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1407,(R Z5478 u102 102),Z1407,Z1407⟩,⟨Z2150,Z6323,Z2150,Z2150⟩,⟨(R u113 Z2955 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z658 79),Z4484,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5645,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2353,Z6455,Z2353,Z2353⟩,⟨(R u63 Z3127 63),(R (R Z7533 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4879 u48 48) u72 72) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1824,(R (R (R Z5807 u48 48) u102 102) u112 112),Z1824,Z1824⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6632,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3258 127),Z7660,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1241,Z5297,Z1241,Z1241⟩,⟨Z2040,Z6131,Z2040,Z2040⟩,⟨(R Z2802 u102 102),(R Z7027 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z437 65),Z3848,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,(R Z5522 u90 90),Z1470,Z1470⟩,⟨Z2182,(R (R Z6360 u24 24) u88 88),Z2182,Z2182⟩,⟨Z2990,(R (R Z7408 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z705,(R (R (R Z4608 u48 48) u102 102) u112 112),Z705,Z705⟩,⟨(R Z1654 u88 88),Z5707,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2384,(R Z6516 u108 108),Z2384,Z2384⟩,⟨Z3194,(R (R Z7550 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z950,(R Z5105 u90 90),Z950,Z950⟩,⟨Z1871,(R (R Z5832 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u113 Z2636 113),Z6668,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3295 127),Z7696,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3668,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1294,Z5363,Z1294,Z1294⟩,⟨Z2096,Z6164,Z2096,Z2096⟩,⟨(R u127 Z2852 127),(R (R Z7089 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z486 76),Z3881,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1503,(R (R Z5552 u90 90) u102 102),Z1503,Z1503⟩,⟨(R Z2238 u108 108),(R (R (R Z6383 u24 24) u88 88) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3019 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z721,(R (R Z4696 u48 48) u112 112),Z721,Z721⟩,⟨Z1734,(R (R Z5748 u48 48) u112 112),Z1734,Z1734⟩,⟨(R u49 Z2511 49),Z6559,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3215,Z7567,Z3215,Z3215⟩⟩,⟨⟨(R u82 Z1000 82),(R (R Z5153 u48 48) u112 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1920 u102 102),(R (R Z5863 u48 48) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2680,Z6891,Z2680,Z2680⟩,⟨Z3380,Z7742,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z263,Z3732,Z263,Z263⟩,⟨Z1375,(R (R Z5414 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2133,Z6280,Z2133,Z2133⟩,⟨Z2906,Z7118,Z2906,Z2906⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4356 u48 48) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1520,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1520,Z1520⟩,⟨Z2318,Z6411,Z2318,Z2318⟩,⟨Z3086,(R (R Z7516 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,(R (R Z5784 u48 48) u112 112),Z1797,Z1797⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6591,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3235 63),Z7633,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z1063,(R Z5228 u90 90),Z1063,Z1063⟩,⟨Z1938,(R (R Z6046 u24 24) u88 88),Z1938,Z1938⟩,⟨Z2700,Z6961,Z2700,Z2700⟩,⟨Z3465,Z7765,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R Z7844 u108 108),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),Z5272,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2022,Z6091,Z2022,Z2022⟩,⟨Z2774,Z7007,Z2774,Z2774⟩⟩,⟨⟨(R Z349 u72 72),Z3814,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u76 Z1426 76),Z5501,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2154,(R Z6331 u108 108),Z2154,Z2154⟩,⟨Z2965,(R (R Z7317 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z671,(R (R Z4500 u48 48) u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5656,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2357,Z6472,Z2357,Z2357⟩,⟨(R u127 Z3152 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z4888 u72 72),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z1832,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1832,Z1832⟩,⟨(R u49 Z2596 49),Z6640,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3262 127),Z7671,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1260,(R (R Z5309 u48 48) u112 112),Z1260,Z1260⟩,⟨Z2049,Z6139,Z2049,Z2049⟩,⟨(R u63 Z2814 63),Z7032,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,(R Z5529 u90 90),Z1480,Z1480⟩,⟨(R Z2186 u108 108),(R (R Z6367 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2997,Z7452,Z2997,Z2997⟩⟩,⟨⟨Z709,Z4628,Z709,Z709⟩,⟨Z1659,Z5716,Z1659,Z1659⟩,⟨(R Z2397 u112 112),Z6535,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3198,(R (R Z7555 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z961,(R Z5112 u90 90),Z961,Z961⟩,⟨Z1885,(R (R Z5843 u48 48) u112 112),Z1885,Z1885⟩,⟨Z2664,(R Z6679 u108 108),Z2664,Z2664⟩,⟨Z3317,Z7706,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3689,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1301,(R Z5373 u102 102),Z1301,Z1301⟩,⟨Z2108,(R (R Z6240 u24 24) u88 88),Z2108,Z2108⟩,⟨Z2870,(R (R Z7093 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨Z512,(R (R (R Z4036 u48 48) u72 72) u112 112),Z512,Z512⟩,⟨Z1507,(R (R Z5558 u90 90) u102 102),Z1507,Z1507⟩,⟨Z2245,(R (R Z6390 u24 24) u88 88),Z2245,Z2245⟩,⟨(R u127 Z3045 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4716 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1759 u102 102),(R (R (R Z5757 u48 48) u102 102) u112 112),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2521 49),Z6566,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3220,Z7601,Z3220,Z3220⟩⟩,⟨⟨(R u82 (R u68 Z1010 68) 82),(R (R Z5168 u48 48) u112 112),(R u82 (R u68 Z1010 68) 82),(R u82 (R u68 Z1010 68) 82)⟩,⟨Z1926,(R (R Z5870 u48 48) u112 112),Z1926,Z1926⟩,⟨Z2686,(R (R Z6946 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3397,Z7747,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z281,Z3745,Z281,Z281⟩,⟨Z1388,(R Z5424 u90 90),Z1388,Z1388⟩,⟨Z2137,(R (R Z6294 u24 24) u88 88),Z2137,Z2137⟩,⟨(R Z2910 u88 88),Z7131,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R Z4392 u90 90),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1534,Z5601,Z1534,Z1534⟩,⟨Z2328,Z6420,Z2328,Z2328⟩,⟨Z3094,(R (R Z7520 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z752 79),(R Z4852 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R Z5790 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2544 49),Z6603,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3244 63),(R Z7638 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z1074 u81 81),Z5237,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1942,Z6054,Z1942,Z1942⟩,⟨(R u113 Z2727 113),Z6975,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3506,Z7774,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3595,(R Z7848 u108 108),(R u65 Z32 65)⟩,⟨Z1174,(R Z5278 u102 102),Z1174,Z1174⟩,⟨Z2028,Z6100,Z2028,Z2028⟩,⟨Z2783,Z7012,Z2783,Z2783⟩⟩,⟨⟨(R Z377 u24 24),Z3826,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u76 Z1430 76),(R Z5509 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2168,Z6344,Z2168,Z2168⟩,⟨Z2977,(R Z7348 u108 108),Z2977,Z2977⟩⟩,⟨⟨Z690,Z4516,Z690,Z690⟩,⟨Z1606,(R (R Z5668 u48 48) u112 112),Z1606,Z1606⟩,⟨Z2367,Z6492,Z2367,Z2367⟩,⟨(R u127 Z3163 127),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z917,(R (R (R Z4899 u48 48) u72 72) u112 112),Z917,Z917⟩,⟨Z1850,Z5818,Z1850,Z1850⟩,⟨(R u113 Z2621 113),Z6652,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3266 63),(R Z7679 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5329 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),Z6147,(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R u127 Z2834 127),(R (R Z7068 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨Z1494,(R Z5535 u90 90),Z1494,Z1494⟩,⟨Z2192,(R (R Z6374 u24 24) u88 88),Z2192,Z2192⟩,⟨Z3008,(R (R Z7489 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨Z713,Z4648,Z713,Z713⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5725,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2401,Z6543,Z2401,Z2401⟩,⟨Z3203,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R Z967 u81 81),Z5136,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1896,(R (R Z5849 u48 48) u112 112),Z1896,Z1896⟩,⟨Z2668,Z6691,Z2668,Z2668⟩,⟨Z3325,(R Z7726 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3697,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1311,Z5381,Z1311,Z1311⟩,⟨Z2113,Z6255,Z2113,Z2113⟩,⟨(R Z2883 u24 24),Z7099,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4176 u48 48) u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1512,(R Z5567 u90 90),Z1512,Z1512⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z6395 u24 24) u88 88),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u127 Z3056 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4732,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1770,Z5769,Z1770,Z1770⟩,⟨(R u113 Z2527 113),Z6575,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,(R Z7613 u108 108),Z3224,Z3224⟩⟩,⟨⟨Z1025,(R (R Z5183 u48 48) u112 112),Z1025,Z1025⟩,⟨Z1930,Z5903,Z1930,Z1930⟩,⟨Z2692,(R (R Z6951 u24 24) u88 88),Z2692,Z2692⟩,⟨Z3418,Z7755,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z3763,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1394,Z5441,Z1394,Z1394⟩,⟨Z2141,Z6304,Z2141,Z2141⟩,⟨(R u49 Z2921 49),Z7146,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4419 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1541,(R (R Z5613 u48 48) u112 112),Z1541,Z1541⟩,⟨Z2339,(R Z6432 u108 108),Z2339,Z2339⟩,⟨(R Z3118 u108 108),(R (R Z7524 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4864 u48 48) u72 72) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,(R Z5796 u102 102),Z1814,Z1814⟩,⟨(R u113 Z2568 113),(R Z6612 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3250 127),Z7644,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z1086,Z5245,Z1086,Z1086⟩,⟨Z1978,Z6063,Z1978,Z1978⟩,⟨(R u113 Z2738 113),Z6983,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,Z7801,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,Z7817,(R u1 Z5 1)⟩,⟨Z1111,(R Z5259 u102 102),Z1111,Z1111⟩,⟨Z2006,Z6075,Z2006,Z2006⟩,⟨Z2750,Z6995,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z309 15),Z3774,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1401,(R (R Z5469 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2147,Z6312,Z2147,Z2147⟩,⟨(R u113 Z2947 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4456 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1549 u90 90),Z5636,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2345,Z6444,Z2345,Z2345⟩,⟨(R Z3123 u108 108),(R (R Z7529 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4873 u72 72) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1820,(R Z5801 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2573 113),Z6624,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3255 127),Z7649,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,⟨Z1181,(R (R Z5294 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2034,(R (R Z6116 u24 24) u88 88),Z2034,Z2034⟩,⟨Z2797,(R Z7022 u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z415 1),Z3842,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1442 u90 90),(R Z5518 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2179,(R (R Z6356 u24 24) u88 88),Z2179,Z2179⟩,⟨Z2987,(R (R Z7403 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨Z702,(R Z4593 u102 102),Z702,Z702⟩,⟨Z1644,(R (R Z5698 u48 48) u112 112),Z1644,Z1644⟩,⟨(R Z2374 u48 48),Z6507,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3177,(R (R (R Z7547 u24 24) u88 88) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z943,Z5072,Z943,Z943⟩,⟨(R u68 Z1860 68),Z5826,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2633 113),Z6660,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3291 127),Z7688,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3663,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1289,Z5350,Z1289,Z1289⟩,⟨Z2083,Z6156,Z2083,Z2083⟩,⟨(R u127 Z2847 127),(R (R Z7086 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z483 u12 12),Z3878,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1500,(R (R (R Z5547 u48 48) u90 90) u112 112),Z1500,Z1500⟩,⟨Z2235,(R (R Z6380 u24 24) u88 88),Z2235,Z2235⟩,⟨(R Z3016 u90 90),(R (R Z7497 u24 24) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z718,(R (R Z4680 u48 48) u112 112),Z718,Z718⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6552 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3212,(R (R Z7564 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R (R (R Z996 u4 4) u18 18) u24 24),Z5146,(R (R (R Z996 u4 4) u18 18) u24 24),(R (R (R Z996 u4 4) u18 18) u24 24)⟩,⟨Z1917,(R (R Z5857 u48 48) u112 112),Z1917,Z1917⟩,⟨Z2673,Z6710,Z2673,Z2673⟩,⟨Z3375,Z7739,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z249,Z3726,Z249,Z249⟩,⟨Z1369,(R (R Z5408 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2125,(R Z6275 u108 108),Z2125,Z2125⟩,⟨Z2896,Z7104,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z556 79),(R Z4280 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1517,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1517,Z1517⟩,⟨Z2295,(R (R Z6400 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3068,(R (R Z7513 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4780 u48 48) u72 72) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1789,(R (R Z5775 u48 48) u112 112),Z1789,Z1789⟩,⟨(R u113 Z2534 113),(R Z6584 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3229,(R Z7623 u108 108),Z3229,Z3229⟩⟩,⟨⟨Z1053,(R Z5224 u90 90),Z1053,Z1053⟩,⟨Z1935,Z6031,Z1935,Z1935⟩,⟨Z2697,(R (R Z6956 u24 24) u88 88),Z2697,Z2697⟩,⟨Z3458,(R Z7762 u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R Z7836 u108 108),(R u1 Z15 1)⟩,⟨(R u82 Z1121 82),Z5267,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2015,(R Z6083 u108 108),Z2015,Z2015⟩,⟨Z2768,Z6999,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z343 79),Z3799,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1409,(R (R Z5484 u48 48) u112 112),Z1409,Z1409⟩,⟨Z2151,Z6324,Z2151,Z2151⟩,⟨(R u113 Z2956 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z659 79),Z4488,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5648 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2354,Z6456,Z2354,Z2354⟩,⟨(R u63 Z3128 63),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4885 u48 48) u72 72) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1826,(R Z5809 u102 102),Z1826,Z1826⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6635 u108 108),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3259 127),Z7663,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1242,(R (R Z5299 u48 48) u112 112),Z1242,Z1242⟩,⟨Z2042,Z6132,Z2042,Z2042⟩,⟨(R Z2803 u102 102),(R Z7029 u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R (R Z5523 u90 90) u102 102),Z1471,Z1471⟩,⟨(R Z2183 u108 108),(R (R Z6362 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2991,(R (R Z7410 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z706,(R Z4612 u102 102),Z706,Z706⟩,⟨Z1655,Z5710,Z1655,Z1655⟩,⟨Z2393,Z6518,Z2393,Z2393⟩,⟨Z3195,(R (R Z7551 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z951,(R (R Z5106 u90 90) u102 102),Z951,Z951⟩,⟨Z1873,(R (R Z5833 u48 48) u112 112),Z1873,Z1873⟩,⟨Z2645,Z6672,Z2645,Z2645⟩,⟨(R u127 Z3297 127),Z7697,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3670,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1295,(R (R Z5369 u48 48) u112 112),Z1295,Z1295⟩,⟨Z2104,Z6168,Z2104,Z2104⟩,⟨Z2855,(R (R (R Z7090 u24 24) u88 88) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z489 76),Z3882,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1504,(R (R Z5553 u90 90) u102 102),Z1504,Z1504⟩,⟨(R Z2240 u108 108),(R (R (R Z6384 u24 24) u88 88) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z7501 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z722,Z4704,Z722,Z722⟩,⟨Z1735,(R (R Z5749 u48 48) u112 112),Z1735,Z1735⟩,⟨(R u49 Z2514 49),Z6562,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3216,Z7587,Z3216,Z3216⟩⟩,⟨⟨(R u68 Z1004 68),Z5155,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1922 u102 102),(R (R Z5864 u48 48) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2682,Z6893,Z2682,Z2682⟩,⟨Z3392,(R Z7743 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z267,Z3735,Z267,Z267⟩,⟨Z1376,Z5415,Z1376,Z1376⟩,⟨Z2134,Z6283,Z2134,Z2134⟩,⟨(R Z2907 u88 88),(R Z7123 u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4372 u90 90),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1528,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1528,Z1528⟩,⟨Z2319,Z6412,Z2319,Z2319⟩,⟨Z3087,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4819 u72 72) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1798,(R (R Z5785 u48 48) u112 112),Z1798,Z1798⟩,⟨Z2541,Z6595,Z2541,Z2541⟩,⟨(R u63 Z3237 63),Z7634,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z1070 u81 81),(R (R (R Z5231 u48 48) u90 90) u112 112),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1939,(R (R Z6047 u24 24) u88 88),Z1939,Z1939⟩,⟨(R u49 Z2706 49),Z6971,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,Z7766,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R Z7845 u108 108),(R u65 Z27 65)⟩,⟨(R Z1154 u24 24),(R (R Z5273 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2024,Z6095,Z2024,Z2024⟩,⟨Z2776,Z7009,Z2776,Z2776⟩⟩,⟨⟨Z368,Z3816,Z368,Z368⟩,⟨Z1427,Z5506,Z1427,Z1427⟩,⟨Z2155,(R Z6332 u108 108),Z2155,Z2155⟩,⟨Z2966,(R (R Z7318 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z676,Z4504,Z676,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5659 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2358,(R Z6476 u108 108),Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R (R (R Z4890 u48 48) u72 72) u112 112),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨Z1835,(R Z5814 u102 102),Z1835,Z1835⟩,⟨(R u49 Z2597 49),Z6643,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3263 127),(R Z7673 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1273,Z5312,Z1273,Z1273⟩,⟨(R Z2051 u48 48),Z6140,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u63 Z2815 63),Z7034,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3864,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R Z5531 u90 90),Z1481,Z1481⟩,⟨(R Z2188 u108 108),(R (R Z6368 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3002,(R Z7456 u108 108),Z3002,Z3002⟩⟩,⟨⟨Z710,(R (R Z4636 u48 48) u112 112),Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5718 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6536,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3200,(R (R Z7556 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z964 u81 81),Z5128,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1892,Z5845,Z1892,Z1892⟩,⟨Z2665,(R Z6683 u108 108),Z2665,Z2665⟩,⟨Z3318,Z7711,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3690,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,Z5377,Z1304,Z1304⟩,⟨Z2109,Z6244,Z2109,Z2109⟩,⟨Z2871,(R (R Z7094 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z531 15),Z4124,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1509,(R Z5559 u90 90),Z1509,Z1509⟩,⟨Z2250,(R (R Z6391 u24 24) u88 88),Z2250,Z2250⟩,⟨(R u127 Z3049 127),(R (R Z7505 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4720 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1760 u66 66) u102 102),(R Z5759 u102 102),(R (R Z1760 u66 66) u102 102),(R (R Z1760 u66 66) u102 102)⟩,⟨(R u49 Z2524 49),Z6568,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3221,Z7605,Z3221,Z3221⟩⟩,⟨⟨(R u82 Z1011 82),(R (R Z5174 u48 48) u112 112),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1927,(R (R Z5871 u48 48) u112 112),Z1927,Z1927⟩,⟨Z2688,(R (R Z6947 u24 24) u88 88),Z2688,Z2688⟩,⟨Z3399,Z7750,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3746,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1390,(R Z5428 u90 90),Z1390,Z1390⟩,⟨Z2138,(R (R Z6295 u24 24) u88 88),Z2138,Z2138⟩,⟨(R Z2911 u88 88),(R Z7132 u108 108),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4396 u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1535,(R (R Z5604 u48 48) u112 112),Z1535,Z1535⟩,⟨Z2329,Z6423,Z2329,Z2329⟩,⟨Z3106,(R (R Z7521 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4859 u72 72) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1809,(R Z5791 u102 102),Z1809,Z1809⟩,⟨(R u49 Z2546 49),Z6604,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3247 63),Z7640,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z1075 u81 81),(R Z5238 u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1943,Z6056,Z1943,Z1943⟩,⟨(R u113 Z2731 113),Z6978,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3508,(R Z7782 u108 108),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3613,Z7849,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1176 u88 88),(R (R (R Z5281 u48 48) u102 102) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2029,Z6108,Z2029,Z2029⟩,⟨Z2788,Z7014,Z2788,Z2788⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z3827,(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R u76 Z1437 76),(R Z5510 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2169,Z6348,Z2169,Z2169⟩,⟨Z2978,(R (R Z7398 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z691,(R (R Z4540 u48 48) u112 112),Z691,Z691⟩,⟨(R Z1628 u24 24),(R (R (R Z5676 u48 48) u102 102) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2368,Z6495,Z2368,Z2368⟩,⟨(R u127 Z3164 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z922,(R (R (R Z4900 u48 48) u72 72) u112 112),Z922,Z922⟩,⟨(R u68 Z1851 68),(R (R Z5819 u48 48) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2622 113),(R Z6654 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3268 63),(R Z7681 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5331 u90 90) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R Z2079 u72 72) u102 102),Z6148,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z2837 127),(R (R Z7082 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨Z1495,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1495,Z1495⟩,⟨Z2203,(R (R Z6375 u24 24) u88 88),Z2203,Z2203⟩,⟨Z3012,(R (R Z7490 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z714,Z4656,Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5728 u48 48) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6544,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z969 u81 81),Z5138,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1897,Z5850,Z1897,Z1897⟩,⟨Z2669,Z6695,Z2669,Z2669⟩,⟨Z3326,Z7731,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3699,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1314 u18 18),(R (R (R Z5386 u48 48) u102 102) u112 112),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2115,Z6256,Z2115,Z2115⟩,⟨(R Z2884 u24 24),Z7100,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4208,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1513,(R (R (R Z5568 u48 48) u90 90) u112 112),Z1513,Z1513⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R Z6396 u24 24) u88 88),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u127 Z3057 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4758 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1783,(R (R Z5770 u48 48) u112 112),Z1783,Z1783⟩,⟨(R u113 Z2528 113),Z6576,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3225,Z7614,Z3225,Z3225⟩⟩,⟨⟨Z1046,(R (R Z5187 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1931,Z5911,Z1931,Z1931⟩,⟨Z2693,(R (R Z6952 u24 24) u88 88),Z2693,Z2693⟩,⟨Z3420,Z7757,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u102 102),Z3765,(R (R (R Z299 u66 66) u72 72) u102 102),(R (R (R Z299 u66 66) u72 72) u102 102)⟩,⟨Z1395,Z5451,Z1395,Z1395⟩,⟨Z2142,Z6306,Z2142,Z2142⟩,⟨(R u49 Z2932 49),Z7150,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4420 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1542,Z5615,Z1542,Z1542⟩,⟨Z2340,Z6435,Z2340,Z2340⟩,⟨Z3119,(R (R Z7525 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z760 15),(R Z4866 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,(R Z5797 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2569 113),Z6615,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3251 127),Z7645,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z1096,Z5248,Z1096,Z1096⟩,⟨Z1989,Z6064,Z1989,Z1989⟩,⟨(R u113 Z2739 113),Z6986,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,Z7806,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3553,Z7828,(R u1 Z8 1)⟩,⟨Z1112,Z5261,Z1112,Z1112⟩,⟨Z2007,Z6076,Z2007,Z2007⟩,⟨Z2753,(R Z6996 u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3793,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1403,Z5471,Z1403,Z1403⟩,⟨Z2148,Z6316,Z2148,Z2148⟩,⟨(R u113 Z2952 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z656 79),Z4464,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1551 u90 90),(R (R Z5639 u48 48) u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨Z3124,(R (R Z7530 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4874 u72 72) u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1821,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1821,Z1821⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6628,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3256 127),Z7650,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1235,Z5295,Z1235,Z1235⟩,⟨Z2036,Z6120,Z2036,Z2036⟩,⟨(R Z2800 u102 102),Z7025,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3843,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,(R Z5520 u90 90),Z1447,Z1447⟩,⟨Z2180,(R (R Z6358 u24 24) u88 88),Z2180,Z2180⟩,⟨Z2988,(R (R Z7404 u24 24) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z703,(R Z4596 u102 102),Z703,Z703⟩,⟨Z1645,Z5700,Z1645,Z1645⟩,⟨Z2380,Z6512,Z2380,Z2380⟩,⟨Z3185,(R (R Z7548 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨Z948,Z5078,Z948,Z948⟩,⟨(R u68 Z1863 68),(R (R Z5828 u48 48) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2634 113),Z6663,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3292 127),Z7691,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z194,Z3665,Z194,Z194⟩,⟨Z1291,Z5352,Z1291,Z1291⟩,⟨Z2084,Z6159,Z2084,Z2084⟩,⟨(R u127 Z2849 127),(R (R Z7087 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z484,Z3879,Z484,Z484⟩,⟨Z1501,(R Z5550 u90 90),Z1501,Z1501⟩,⟨(R Z2236 u108 108),(R (R (R Z6381 u24 24) u88 88) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3017 u90 90),(R (R Z7498 u24 24) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z719,Z4688,Z719,Z719⟩,⟨Z1723,(R (R Z5739 u48 48) u112 112),Z1723,Z1723⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6555,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3213,(R (R Z7565 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u82 Z998 82),(R Z5148 u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1918 u102 102),(R (R Z5858 u48 48) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2678,Z6712,Z2678,Z2678⟩,⟨Z3376,Z7740,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z261,Z3727,Z261,Z261⟩,⟨Z1370,(R (R Z5412 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2130,(R Z6276 u108 108),Z2130,Z2130⟩,⟨Z2897,Z7106,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4300 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1518,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1518,Z1518⟩,⟨Z2300,Z6407,Z2300,Z2300⟩,⟨Z3071,(R (R Z7514 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z746 79),(R Z4789 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1791,(R (R Z5779 u48 48) u112 112),Z1791,Z1791⟩,⟨(R u113 Z2535 113),Z6587,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3232 63),Z7627,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z1057,(R Z5225 u90 90),Z1057,Z1057⟩,⟨Z1936,Z6039,Z1936,Z1936⟩,⟨Z2698,(R (R Z6957 u24 24) u88 88),Z2698,Z2698⟩,⟨Z3460,Z7763,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7839,(R u1 Z18 1)⟩,⟨(R Z1126 u88 88),(R Z5268 u102 102),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2016,(R Z6084 u108 108),Z2016,Z2016⟩,⟨Z2769,Z7000,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1412,Z5486,Z1412,Z1412⟩,⟨Z2152,Z6326,Z2152,Z2152⟩,⟨(R u113 Z2958 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4492,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5653,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2355,Z6460,Z2355,Z2355⟩,⟨(R u63 Z3140 63),(R (R Z7535 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u82 Z903 82),(R Z4886 u72 72),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1829,(R (R (R Z5811 u48 48) u102 102) u112 112),Z1829,Z1829⟩,⟨Z2594,(R Z6636 u108 108),Z2594,Z2594⟩,⟨(R u127 Z3260 127),Z7665,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1248,(R (R Z5307 u48 48) u112 112),Z1248,Z1248⟩,⟨Z2043,Z6135,Z2043,Z2043⟩,⟨(R Z2804 u102 102),(R Z7030 u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,(R Z5525 u90 90),Z1478,Z1478⟩,⟨(R Z2184 u108 108),(R (R Z6363 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2992,(R Z7429 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z707,(R Z4616 u102 102),Z707,Z707⟩,⟨(R Z1656 u88 88),(R (R Z5713 u48 48) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6519,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3196,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z952,(R Z5108 u90 90),Z952,Z952⟩,⟨Z1874,Z5838,Z1874,Z1874⟩,⟨Z2647,(R Z6675 u108 108),Z2647,Z2647⟩,⟨(R u127 Z3299 127),(R Z7700 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3680,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1298,Z5371,Z1298,Z1298⟩,⟨Z2105,Z6236,Z2105,Z2105⟩,⟨Z2859,(R (R Z7091 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z498 76),Z3885,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1505,(R (R (R (R Z5555 u48 48) u90 90) u102 102) u112 112),Z1505,Z1505⟩,⟨Z2241,(R (R Z6387 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u63 Z3025 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z723,Z4708,Z723,Z723⟩,⟨Z1736,Z5752,Z1736,Z1736⟩,⟨(R u49 Z2515 49),Z6563,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3217,Z7595,Z3217,Z3217⟩⟩,⟨⟨Z1005,Z5156,Z1005,Z1005⟩,⟨Z1923,(R (R Z5865 u48 48) u112 112),Z1923,Z1923⟩,⟨Z2684,Z6899,Z2684,Z2684⟩,⟨Z3393,Z7744,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z270,Z3739,Z270,Z270⟩,⟨Z1381,Z5417,Z1381,Z1381⟩,⟨Z2135,Z6288,Z2135,Z2135⟩,⟨(R Z2908 u88 88),Z7127,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4376 u90 90),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1529,(R Z5585 u90 90),Z1529,Z1529⟩,⟨Z2326,Z6415,Z2326,Z2326⟩,⟨Z3091,(R (R Z7518 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R (R Z4822 u48 48) u72 72) u90 90) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1799,Z5788,Z1799,Z1799⟩,⟨(R u49 Z2542 49),Z6596,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3239 63),Z7636,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z1071 u81 81),(R Z5234 u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1940,(R (R Z6048 u24 24) u88 88),Z1940,Z1940⟩,⟨(R u49 Z2707 49),Z6972,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,Z7767,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R Z7846 u108 108),(R u65 Z28 65)⟩,⟨Z1167,Z5275,Z1167,Z1167⟩,⟨Z2025,Z6096,Z2025,Z2025⟩,⟨Z2778,Z7010,Z2778,Z2778⟩⟩,⟨⟨(R Z375 u4 4),Z3817,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u76 Z1428 76),Z5507,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2156,Z6336,Z2156,Z2156⟩,⟨Z2972,(R (R Z7319 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨Z688,Z4508,Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5661,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2365,Z6483,Z2365,Z2365⟩,⟨(R u127 Z3154 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R (R Z4894 u48 48) u72 72) u112 112),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,⟨Z1845,(R Z5816 u102 102),Z1845,Z1845⟩,⟨(R u49 Z2598 49),Z6647,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3264,Z7674,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1274,(R Z5327 u90 90),Z1274,Z1274⟩,⟨Z2062,Z6143,Z2062,Z2062⟩,⟨(R u63 Z2823 63),Z7036,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,(R Z5532 u90 90),Z1490,Z1490⟩,⟨Z2189,(R (R Z6371 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3003,(R Z7480 u108 108),Z3003,Z3003⟩⟩,⟨⟨Z711,Z4637,Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5721 u48 48) u102 102) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2399 u102 102),Z6539,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3201,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R Z965 u81 81),(R Z5129 u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1893,(R (R Z5847 u48 48) u112 112),Z1893,Z1893⟩,⟨Z2666,(R Z6684 u108 108),Z2666,Z2666⟩,⟨Z3320,(R Z7718 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3691,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R (R Z5378 u48 48) u112 112),Z1307,Z1307⟩,⟨Z2110,Z6248,Z2110,Z2110⟩,⟨Z2880,Z7096,Z2880,Z2880⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4140,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1510,(R Z5560 u90 90),Z1510,Z1510⟩,⟨Z2256,(R (R Z6392 u24 24) u88 88),Z2256,Z2256⟩,⟨(R u127 Z3050 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4728,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1761 u66 66) u102 102),(R (R Z5764 u48 48) u112 112),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u113 Z2525 113),Z6571,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3222,Z7608,Z3222,Z3222⟩⟩,⟨⟨(R u82 (R u68 Z1012 68) 82),Z5177,(R u82 (R u68 Z1012 68) 82),(R u82 (R u68 Z1012 68) 82)⟩,⟨Z1928,Z5872,Z1928,Z1928⟩,⟨Z2690,(R (R Z6948 u24 24) u88 88),Z2690,Z2690⟩,⟨Z3412,Z7752,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z3747,(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨Z1392,(R Z5430 u90 90),Z1392,Z1392⟩,⟨Z2139,(R (R Z6296 u24 24) u88 88),Z2139,Z2139⟩,⟨Z2912,Z7133,Z2912,Z2912⟩⟩,⟨⟨Z618,(R Z4400 u90 90),Z618,Z618⟩,⟨Z1536,Z5606,Z1536,Z1536⟩,⟨Z2330,Z6424,Z2330,Z2330⟩,⟨Z3112,(R (R Z7522 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z754 79),(R Z4861 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1812,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1812,Z1812⟩,⟨(R u49 Z2547 49),Z6608,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3248 127),Z7642,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z1076,Z5240,Z1076,Z1076⟩,⟨Z1944,Z6059,Z1944,Z1944⟩,⟨(R u113 Z2732 113),Z6979,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3510,(R Z7790 u108 108),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3614,Z7850,(R u1 Z40 1)⟩,⟨(R Z1177 u88 88),(R Z5283 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2030,Z6112,Z2030,Z2030⟩,⟨Z2790,Z7015,Z2790,Z2790⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z3829,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1438,(R Z5511 u90 90),Z1438,Z1438⟩,⟨Z2170,(R (R Z6350 u24 24) u88 88),Z2170,Z2170⟩,⟨Z2981,(R (R Z7399 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨Z692,(R (R Z4576 u48 48) u112 112),Z692,Z692⟩,⟨Z1629,(R (R Z5689 u48 48) u112 112),Z1629,Z1629⟩,⟨(R Z2369 u48 48),Z6500,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3165 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z935,(R Z5059 u90 90),Z935,Z935⟩,⟨(R u68 Z1854 68),Z5820,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2623 113),(R Z6655 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3269 63),Z7683,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3647,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5333 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z6151 u108 108),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u127 Z2840 127),(R (R Z7083 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z478,Z3875,Z478,Z478⟩,⟨Z1496,(R Z5541 u90 90),Z1496,Z1496⟩,⟨Z2204,(R (R Z6376 u24 24) u88 88),Z2204,Z2204⟩,⟨(R Z3013 u90 90),(R (R Z7491 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z715,(R (R Z4660 u48 48) u112 112),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5734 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6547,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,(R (R Z7561 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z970,(R Z5139 u102 102),Z970,Z970⟩,⟨Z1911,Z5851,Z1911,Z1911⟩,⟨Z2670,Z6696,Z2670,Z2670⟩,⟨Z3327,Z7733,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3701,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R Z5388 u102 102),Z1341,Z1341⟩,⟨Z2116,Z6260,Z2116,Z2116⟩,⟨Z2886,Z7101,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z550 79),(R Z4220 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1514,(R Z5569 u90 90),Z1514,Z1514⟩,⟨(R Z2266 u12 12),(R (R Z6397 u24 24) u88 88),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3061 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4764 u48 48) u72 72) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1786,Z5771,Z1786,Z1786⟩,⟨(R u113 Z2530 113),Z6579,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3226,Z7615,Z3226,Z3226⟩⟩,⟨⟨Z1048,(R (R Z5188 u48 48) u112 112),Z1048,Z1048⟩,⟨Z1932,Z5915,Z1932,Z1932⟩,⟨Z2694,(R (R Z6953 u24 24) u88 88),Z2694,Z2694⟩,⟨Z3451,Z7758,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z300,Z3767,Z300,Z300⟩,⟨Z1396,Z5452,Z1396,Z1396⟩,⟨Z2144,Z6308,Z2144,Z2144⟩,⟨(R u113 Z2940 113),(R Z7158 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4424,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1546,(R (R (R Z5621 u48 48) u102 102) u112 112),Z1546,Z1546⟩,⟨Z2342,Z6436,Z2342,Z2342⟩,⟨(R Z3120 u108 108),(R (R (R Z7526 u24 24) u88 88) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4867 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R (R (R Z5798 u48 48) u102 102) u112 112),Z1817,Z1817⟩,⟨(R u113 Z2570 113),Z6616,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3252 127),Z7646,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u82 Z1107 82),(R Z5249 u102 102),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1990,Z6067,Z1990,Z1990⟩,⟨(R u113 Z2743 113),Z6992,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,(R Z7808 u108 108),Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29700 ok29700)
