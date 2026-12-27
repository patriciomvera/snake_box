import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s35283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 7748380183268449107976) (lf 57349)) (node (lf 8117414157133615890572) (lf 1008906383028650038) (lf 8560199080687033729084) (lf 8117414157133615890572)) (node (lf 97926681079912863791333380) (lf 7527091322972686172188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846266603) (lf 1117004865827897420) (lf 16846266603) (lf 16846266603))) (node (node (lf 13745036271623) (lf 3539297) (lf 7453313345080875483148) (lf 13745036271623)) (node (lf 15503646887) (lf 1135030264486920288) (lf 15503646887) (lf 15503646887)) (node (lf 15906480269) (lf 4832362542) (lf 15906480269) (lf 15906480269)) (node (lf 16913465572) (lf 860290892316508172) (lf 16913465572) (lf 16913465572))) (node (node (lf 1204243) (lf 4496719888) (lf 990899680093700116) (lf 1204243)) (node (lf 133603213631667) (lf 117653516058640) (lf 133603213631667) (lf 133603213631667)) (node (lf 12765696389844703002698) (lf 963882476215304244) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980599005) (lf 909832139229970470) (lf 16980599005) (lf 16980599005))) (node (node (lf 10330428900450345582600) (lf 13086654510) (lf 6936777505910978658346) (lf 10330428900450345582600)) (node (lf 32439015923739) (lf 9150404799263056248856) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876131) (lf 113254932742208) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 945863686705791044) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3293509) (lf 990893082218528776) (lf 1204359)) (node (lf 1564833) (lf 112161125400640) (lf 1044956072983199812) (lf 1564833)) (node (lf 1035945575865442498) (lf 927827290380369948) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 1117015860944175200) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3285391) (lf 8560181039900245147660) (lf 5033271307)) (node (lf 1908921) (lf 1116976278524854288) (lf 1908921) (lf 1908921)) (node (lf 15101190349) (lf 1135019264605519918) (lf 15101190349) (lf 15101190349)) (node (lf 16577781975) (lf 860277698713649172) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 13087146000) (lf 6936741473815424745508) (lf 14161436819)) (node (lf 11363464596172608782356) (lf 981897974504865808) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 123709890977997) (lf 1117012562409111604) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007727) (lf 945860936517435434) (lf 1007727) (lf 1007727))) (node (node (lf 1946378259) (lf 113262784528430) (lf 7305739413381651562546) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 981868287690866712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 1008923970718318656) (lf 7315693605) (lf 7315693605)) (node (lf 3244315) (lf 1062958370959122502) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 8707754990291166740488) (lf 4630618117)) (node (lf 4362346513) (lf 138549404860480) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233316286277107722) (lf 8265123215508996046876) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 747672311309844488) (lf 16040943823) (lf 16040943823))) (node (node (lf 42332338626565) (lf 3219847) (lf 8560027921910960783380) (lf 42332338626565)) (node (lf 11476967565) (lf 4832215056) (lf 11476967565) (lf 11476967565)) (node (lf 1089990970954113218) (lf 963870381587218484) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2105593) (lf 1044940126843371540) (lf 2105593) (lf 2105593))) (node (node (lf 85772108734610) (lf 927848735823216664) (lf 7305757420083579682852) (lf 85772108734610)) (node (lf 135802102669491) (lf 7526974227183351070744) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 1008906378532094006) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 1044940128856637490) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 4295393315) (lf 7305757431078695960632) (lf 14698373275)) (node (lf 16980091067) (lf 963853890657894424) (lf 16980091067) (lf 16980091067)) (node (lf 7986798631) (lf 112157702848584) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 129757136912479) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 990882087370522636) (lf 2617319431)) (node (lf 1351717) (lf 1008919572671741987) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 7516618798) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023667) (lf 120955406639112) (lf 2023667) (lf 2023667))) (node (node (lf 1140973575) (lf 107214597963811) (lf 7231952420594004721684) (lf 1140973575)) (node (lf 11142328850567594852390) (lf 123151745187856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430134423) (lf 112155286831156) (lf 14430134423) (lf 14430134423)) (node (lf 16980598971) (lf 909817291058266148) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 85766403784732) (lf 1062970469345230884) (lf 14429642899)) (node (lf 66524816023605) (lf 837753097467363352) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101304993) (lf 1008908577555349562) (lf 15101304993) (lf 15101304993)) (node (lf 3187075) (lf 882810542942093372) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186381) (lf 7516741684) (lf 990902981044551736) (lf 103914386186381)) (node (lf 11806492703664705601568) (lf 1116978477548290076) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642313) (lf 1135030259721961544) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522863) (lf 6789068426640514777096) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548869) (lf 3277117) (lf 8560054936911655288840) (lf 548869)) (node (lf 778273) (lf 102265520652346) (lf 1044956072446328892) (lf 778273)) (node (lf 125357547602052) (lf 7527109337371195686940) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 963883577471844430) (lf 16040943787) (lf 16040943787))) (node (node (lf 40133852274697) (lf 3309923) (lf 7231970430594467725324) (lf 40133852274697)) (node (lf 11208532105) (lf 83565970915344) (lf 11208532105) (lf 11208532105)) (node (lf 43435743043599) (lf 119852807749678) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147479) (lf 891817738975625228) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422740499) (lf 102265520603152) (lf 8560181044298291658772) (lf 3422740499)) (node (lf 1089973376418857106) (lf 136347495432208) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139091) (lf 1117004865827602484) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050845) (lf 1044940128051331110) (lf 17249050845) (lf 17249050845))) (node (node (lf 10268893321) (lf 107214866432046) (lf 8560118005998136262698) (lf 10268893321)) (node (lf 94905178124558541550600218) (lf 9297996766251510611992) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 7516782656) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 1044942878508122180) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335435) (lf 3227975) (lf 7305757404690416893960) (lf 1335435)) (node (lf 1826971) (lf 117658683621440) (lf 1044956073117417542) (lf 1826971)) (node (lf 57729259987013) (lf 1116978477548503068) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314358860) (lf 105014501302310) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10403029131) (lf 3457393) (lf 8560235083095773691916) (lf 10403029131)) (node (lf 1400875) (lf 837755296490422288) (lf 1400875) (lf 1400875)) (node (lf 1835214) (lf 117655261069358) (lf 1835214) (lf 1835214)) (node (lf 2039929) (lf 860285395295158292) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 107212584632344) (lf 7305712384087305895972) (lf 29139004465171)) (node (lf 1499191) (lf 1117010363385823248) (lf 1499191) (lf 1499191)) (node (lf 121510733389981) (lf 1135030259721961524) (lf 121510733389981) (lf 121510733389981)) (node (lf 909407) (lf 1044928579018416170) (lf 909407) (lf 909407))) (node (node (lf 3959644179) (lf 123151745310766) (lf 990895284060389426) (lf 3959644179)) (node (lf 68723839311931) (lf 1134990677303164952) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241477) (lf 1008926169741606976) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 1044946177043005514) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 1062970467466182664) (lf 9463472261)) (node (lf 15100813469) (lf 119859854393416) (lf 15100813469) (lf 15100813469)) (node (lf 113813212455051) (lf 1116978477548830748) (lf 113813212455051) (lf 113813212455051)) (node (lf 70926084186217) (lf 801715506838388744) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887797112474035109892) (lf 3441021) (lf 7231871355800711905300) (lf 9887797112474035109892)) (node (lf 15906201741) (lf 123151745138704) (lf 15906201741) (lf 15906201741)) (node (lf 8929206034056095482002) (lf 1135007169977434164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018041) (lf 860278799299035172) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 8707709969688055742500) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9297861658262689251352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 963870381587365942) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 882806686598291512) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537051025429) (lf 4832264227) (lf 8560136028093227171896) (lf 33537051025429)) (node (lf 1564735) (lf 9298167903037351002136) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 981897974504865864) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 6051162634893771505672) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 7231871351402665394188) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 981902379597906006) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758980293) (lf 1008906378532012078) (lf 13758980293) (lf 13758980293)) (node (lf 16577880275) (lf 1062924286098661384) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239495) (lf 112161125400643) (lf 990893083023835156) (lf 3154239495)) (node (lf 32439284441139) (lf 100059853537296) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 123151745286196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 120957285687332) (lf 16846250171) (lf 16846250171))) (node (node (lf 7896026202252887867526) (lf 918820090991108124) (lf 6936777503711955402790) (lf 7896026202252887867526)) (node (lf 11511308769138242404376) (lf 927825091356950552) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 876645) (lf 918836583665827898) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 909830485197799484) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638229) (lf 136347495456820) (lf 8560235107285029503032) (lf 103914654638229)) (node (lf 581699) (lf 85766202359836) (lf 581699) (lf 581699)) (node (lf 13282196226605860028488) (lf 7896134317226884448332) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277107) (lf 7453151213295266594824) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 7305712368694143107080) (lf 548883)) (node (lf 778267) (lf 1008908582051905594) (lf 7748524331441874059332) (lf 778267)) (node (lf 98531217821735768226848834) (lf 9297996768450533867548) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9224444023324234301610) (lf 1008919573745631310) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205143287027277828) (lf 3228009) (lf 8560136003903971360780) (lf 9740205143287027277828)) (node (lf 1908903) (lf 83567178874896) (lf 1908903) (lf 1908903)) (node (lf 13893198023) (lf 138546787123246) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 945860934504169484) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 112161125400592) (lf 990907376675209236) (lf 10134659219)) (node (lf 31339638579221) (lf 117653516124176) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139035) (lf 113257214492724) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980484285) (lf 860285396771553322) (lf 16980484285) (lf 16980484285))) (node (node (lf 10805780629) (lf 13086752814) (lf 990899681570095146) (lf 10805780629)) (node (lf 138001394393243) (lf 963853888912883736) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990851) (lf 1008918473160097856) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 909835989198389318) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 8560136001704948105224) (lf 7158066364012550996100)) (node (lf 8191210140627507527822) (lf 123156241842240) (lf 1044956073385853002) (lf 8191210140627507527822)) (node (lf 1663051) (lf 8265060165114212745244) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 127556167467103) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624270987) (lf 3252619) (lf 8707908114877520871436) (lf 13624270987)) (node (lf 10994736881380117200906) (lf 1008892084880637968) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7718232147) (lf 1135030259721961518) (lf 7718232147) (lf 7718232147)) (node (lf 13872528070710259417144) (lf 846758100181942292) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677893637) (lf 83567178965016) (lf 6936804524210208047140) (lf 1677893637)) (node (lf 31339772698647) (lf 1135030259721961488) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103322218653) (lf 837769590544482358) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 860290894866645042) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 136347495284771) (lf 7748515314347014651954) (lf 10537361555)) (node (lf 35738221977629) (lf 8265060162915189489688) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876165) (lf 1135030259721961536) (lf 1876165) (lf 1876165)) (node (lf 3473695) (lf 120960372695122) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074117765) (lf 3227987) (lf 6936642381429482881036) (lf 11074117765)) (node (lf 303139) (lf 138546787188771) (lf 303139) (lf 303139)) (node (lf 8634058124478226456770) (lf 102258474123310) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657395039200723048) (lf 882810539452432392) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13758472331) (lf 3359103) (lf 6936777493816350752788) (lf 13758472331)) (node (lf 1548429) (lf 100059182432272) (lf 1548429) (lf 1548429)) (node (lf 22817685524) (lf 927843783054671924) (lf 22817685524) (lf 22817685524)) (node (lf 8389615707) (lf 860288694903832612) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175955) (lf 1116976278525206552) (lf 990899681167441956) (lf 3691175955)) (node (lf 1515577) (lf 83567715926040) (lf 1515577) (lf 1515577)) (node (lf 193522637217886) (lf 8265060179407863906358) (lf 193522637217886) (lf 193522637217886)) (node (lf 8657969249) (lf 891813887665029176) (lf 8657969249) (lf 8657969249))) (node (node (lf 10477894764999764770828) (lf 113260637044788) (lf 7748515317645549535288) (lf 10477894764999764770828)) (node (lf 516143) (lf 85765397004316) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 1008923970718318664) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 7231754255613330292744) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 6789203536828359393292) (lf 13355786375)) (node (lf 1368103) (lf 1008926174237950042) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 102259413696558) (lf 112713566560397) (lf 112713566560397)) (node (lf 16309182643) (lf 738667311078342668) (lf 16309182643) (lf 16309182643))) (node (node (lf 113259295359110) (lf 89620398407696) (lf 7305757411287486660628) (lf 113259295359110)) (node (lf 63225878470707) (lf 102258876825616) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711950489) (lf 112155286896692) (lf 16711950489) (lf 16711950489)) (node (lf 68727732019261) (lf 1062939679261450276) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31337759301641) (lf 1008892084880695324) (lf 7231970444888118886438) (lf 31337759301641)) (node (lf 136901614297241) (lf 1116976278525083672) (lf 136901614297241) (lf 136901614297241)) (node (lf 942187) (lf 8265060181606887161914) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1044938474622804028) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 138546787147828) (lf 7305793462074738245692) (lf 121506572181645)) (node (lf 1630403) (lf 963856087936040988) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 8265105227498765598796) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 6789140484234552836104) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7231952413996934955016) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 4832362531) (lf 8707773037675025088580) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 85769423683612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 1008923971792142422) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1138699) (lf 3195245) (lf 7748515293456293724172) (lf 1138699)) (node (lf 1351817) (lf 963853888912556048) (lf 1351817) (lf 1351817)) (node (lf 13893165199) (lf 136347495497774) (lf 13893165199) (lf 13893165199)) (node (lf 16712130775) (lf 1044940126306500620) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 119859854393360) (lf 6789149506826970382372) (lf 12013723795)) (node (lf 33538930286629) (lf 963882476215304208) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191345281055680184474) (lf 117655261069364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 882810541734133802) (lf 1056887) (lf 1056887))) (node (node (lf 12416458905) (lf 112161125400622) (lf 8707773023381373927466) (lf 12416458905)) (node (lf 7010609527555859234970) (lf 1134990677303099416) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 963883575726948416) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 120959567388742) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 8560172030501967134728) (lf 2483101701)) (node (lf 6509830173) (lf 136347495432227) (lf 8707908153360427843666) (lf 6509830173)) (node (lf 50033081278475) (lf 7896134290838605381660) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211047) (lf 666607518017028104) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 3473785) (lf 6936714443421567451156) (lf 7453250302387237781643)) (node (lf 1400997) (lf 3490037776) (lf 1400997) (lf 1400997)) (node (lf 63227757748243) (lf 837769590141796404) (lf 63227757748243) (lf 63227757748243)) (node (lf 1693423836756508728) (lf 909832138022010900) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 86321931657363) (lf 83567715835928) (lf 990893084097576996) (lf 86321931657363)) (node (lf 65424633258023) (lf 702645108243398680) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520860) (lf 9297996782744185028662) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 909832140035276850) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 107214597963828) (lf 8560181060790966075442) (lf 12550627475)) (node (lf 11658900736126696767540) (lf 7896134288639582126104) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7986815079) (lf 927853678659469384) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 1062964968028889170) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 8559955859918876213260) (lf 13221798021)) (node (lf 1351843) (lf 1008918477656555596) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 113254932578350) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896947) (lf 909801897895477256) (lf 7986896947) (lf 7986896947))) (node (node (lf 13758603405) (lf 3539327) (lf 990889784488902676) (lf 13758603405)) (node (lf 1062952877562298508) (lf 112155286732816) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12618104422856248672278) (lf 102262098051124) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 1004410480049553444) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893319) (lf 878301993364799516) (lf 8560181053094384680996) (lf 10268893319)) (node (lf 35737953558553) (lf 83570400280600) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585337444088922144) (lf 1116992771199991862) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050849) (lf 120958627864632) (lf 17249050849) (lf 17249050849))) (node (node (lf 10478020867438799912972) (lf 119859854393396) (lf 7748524324844804292664) (lf 10478020867438799912972)) (node (lf 70922862567481) (lf 918820090991198236) (lf 70922862567481) (lf 70922862567481)) (node (lf 66528037642343) (lf 119854284357704) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 8559919828922833928200) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 990889783952031756) (lf 13355901063)) (node (lf 10847144912193109418018) (lf 1135026963804553306) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15906480325) (lf 1008908577555300398) (lf 15906480325) (lf 15906480325)) (node (lf 138555110080740) (lf 860285394758287372) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1224988445433233416) (lf 107212852920336) (lf 8707709960891962720276) (lf 1224988445433233416)) (node (lf 92487031319406406334308386) (lf 1135009369000722448) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16644751512) (lf 123151745351732) (lf 16644751512) (lf 16644751512)) (node (lf 14020102025499227553852) (lf 860290894061338662) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10330320810210796666888) (lf 1116978477548199964) (lf 7453367402570055188518) (lf 10330320810210796666888)) (node (lf 33539064487979) (lf 7527091320773662916632) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1116994970223247418) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 891820491177246788) (lf 3211529) (lf 3211529))) (node (node (lf 8117288054694580748428) (lf 107214598045750) (lf 8707746011679214305340) (lf 8117288054694580748428)) (node (lf 5167980613) (lf 1116978477548339228) (lf 5167980613) (lf 5167980613)) (node (lf 7315742763) (lf 8265123241897275113548) (lf 7315742763) (lf 7315742763)) (node (lf 3211577) (lf 7748371176069194350600) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 6789167505832317108232) (lf 90117)) (node (lf 270363) (lf 1008913531129298998) (lf 8707773033276978577468) (lf 270363)) (node (lf 125907840311429) (lf 9297978754052024352796) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726091) (lf 1135019264605814860) (lf 15906726091) (lf 15906726091))) (node (node (lf 40133315338247) (lf 3162467) (lf 990893082486964236) (lf 40133315338247)) (node (lf 15503515783) (lf 136350381572208) (lf 15503515783) (lf 15503515783)) (node (lf 121509793800333) (lf 112155286831150) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 846753702135431180) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 13086654480) (lf 8560172037099036901396) (lf 1543675923)) (node (lf 837769598262853778) (lf 119852807749648) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765696389844703002650) (lf 981896874993221684) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980598973) (lf 945860936248999974) (lf 16980598973) (lf 16980598973))) (node (node (lf 84122774184073) (lf 100066497314862) (lf 6936804527508742930474) (lf 84122774184073)) (node (lf 67623924949035) (lf 9297978751853001097240) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925351) (lf 117653516124224) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 945863680263340100) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3342661) (lf 8560117987306438590472) (lf 1335431)) (node (lf 1269911) (lf 112163272884288) (lf 1062970471492714564) (lf 1269911)) (node (lf 963883583311200390) (lf 963856087936204828) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429734148749317144652) (lf 1135030259722092640) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2885902347) (lf 3375473) (lf 8707754992490189996044) (lf 2885902347)) (node (lf 1908873) (lf 1134990677302771728) (lf 1908873) (lf 1908873)) (node (lf 15034073292) (lf 1117005965339246638) (lf 15034073292) (lf 15034073292)) (node (lf 16577781943) (lf 738671709124853780) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 138549404860432) (lf 7231889378995314442276) (lf 7748434236364146507923)) (node (lf 11363446580124630417428) (lf 1117005965339246608) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 139103322218715) (lf 1135026961187029044) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 120959098241066) (lf 1007711) (lf 1007711))) (node (node (lf 1946378251) (lf 117658683621422) (lf 8560118010396182773810) (lf 1946378251)) (node (lf 1548349) (lf 1008889885857742872) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 117655261069376) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 945866978798223434) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 990907375869902856) (lf 2483200005)) (node (lf 6509830161) (lf 138546787147840) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 1008892085954936860) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 860280996443275272) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143965709) (lf 3375485) (lf 8707601874500905631764) (lf 42333143965709)) (node (lf 15906201765) (lf 112155286683664) (lf 15906201765) (lf 15906201765)) (node (lf 981902380672499858) (lf 1008906378532012084) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2040041) (lf 1044916484390510612) (lf 2040041) (lf 2040041))) (node (node (lf 83572884127876) (lf 963859940656201752) (lf 7748479277853414228004) (lf 83572884127876)) (node (lf 100617327796375) (lf 8264843990133075312664) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 100063074844726) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 1062954527366152242) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 10939269172) (lf 7453331383668640809016) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 8265123213309972791320) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912794663) (lf 1117004865827602504) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 1062977068226936936) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 8560027917512914272268) (lf 4764803079)) (node (lf 1315079680977813508) (lf 113260637323342) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 59928551661581) (lf 136347495333934) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056435) (lf 1044940126038065160) (lf 2056435) (lf 2056435))) (node (node (lf 3154255887) (lf 13086752803) (lf 7305739396888977145876) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 7516618768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16577650887) (lf 113254932676660) (lf 16577650887) (lf 16577650887)) (node (lf 16846315739) (lf 945860936114782244) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 107212853215260) (lf 8707908128071660404772) (lf 12282159239)) (node (lf 66524279119897) (lf 83567179104280) (lf 66524279119897) (lf 66524279119897)) (node (lf 2105569) (lf 102262098100282) (lf 2105569) (lf 2105569)) (node (lf 3195139) (lf 882808887433527356) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 13087146036) (lf 8560199078488010473528) (lf 121506572230797)) (node (lf 11806492703664705568800) (lf 1134992876326207516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044900) (lf 136347495825480) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162419) (lf 6936642379230459625480) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 6789203534629336137736) (lf 90119)) (node (lf 221207) (lf 107214866481210) (lf 1062970470955843644) (lf 221207)) (node (lf 1026932878448541828) (lf 8264979100320919928860) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846250187) (lf 9150548944137946316878) (lf 16846250187) (lf 16846250187))) (node (node (lf 9739988966106397196292) (lf 3342691) (lf 7453331359479384997900) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 83566373568528) (lf 15637733541) (lf 15637733541)) (node (lf 12322920488879339946054) (lf 123151745286190) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8121147447) (lf 891789698409218060) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422773267) (lf 10939269136) (lf 990902978628632596) (lf 3422773267)) (node (lf 8929061901273685835922) (lf 138546787123216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 1135019264605519924) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050813) (lf 1044926379995160614) (lf 17249050813) (lf 17249050813))) (node (node (lf 12416393367) (lf 4295344163) (lf 8707691958588081111082) (lf 12416393367)) (node (lf 103916399648939) (lf 83567716073496) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 136347495497792) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 1044942872669577284) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597579) (lf 3260743) (lf 7453331357280361742344) (lf 1597579)) (node (lf 1237135) (lf 117660831105088) (lf 1062970471626932294) (lf 1237135)) (node (lf 40136939708425) (lf 1134992876326420508) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484331) (lf 105015709261880) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476770955) (lf 3482023) (lf 8707809035685718540300) (lf 11476770955)) (node (lf 32438747488267) (lf 85766202163216) (lf 32438747488267) (lf 32438747488267)) (node (lf 1835212) (lf 1008926169741606958) (lf 1835212) (lf 1835212)) (node (lf 66528440295481) (lf 801722103908155412) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1946329107) (lf 89620398637080) (lf 990889785562644516) (lf 1946329107)) (node (lf 31339772796967) (lf 1135024762163740688) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 136347495825460) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 1062954526829281322) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107127827) (lf 123158389325870) (lf 8560136024794692288562) (lf 6107127827)) (node (lf 33539064504349) (lf 7600977376260437671960) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241445) (lf 1117012562409111616) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 1044946171204460618) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 8707908112678497615880) (lf 10000343173)) (node (lf 15100813465) (lf 123158389325896) (lf 15100813465) (lf 15100813465)) (node (lf 129207314784459) (lf 1134992876326748188) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242088) (lf 860288693024784392) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887797112474236461060) (lf 3473789) (lf 990883187419037716) (lf 9887797112474236461060)) (node (lf 1548453) (lf 7516569616) (lf 1548453) (lf 1548453)) (node (lf 5570600981) (lf 102258876825652) (lf 5570600981) (lf 5570600981)) (node (lf 2056315) (lf 747687704472633380) (lf 2056315) (lf 2056315))) (node (node (lf 1677910035) (lf 89620399128600) (lf 7305793448880598712356) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 83566373748760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 1116992771199664182) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 882810542673657912) (lf 8658034801) (lf 8658034801))) (node (node (lf 18143888187405) (lf 4832387124) (lf 8707709980683172020280) (lf 18143888187405)) (node (lf 532543) (lf 1116976278525575192) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 1008919572671742024) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 6567671468958578475016) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 6789167508031340363788) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 1008923977362178134) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14832738507) (lf 100063074762798) (lf 14832738507) (lf 14832738507)) (node (lf 16577880243) (lf 860268902083624972) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 113260637044803) (lf 8560117993903508357140) (lf 5301985295)) (node (lf 63225610018867) (lf 100060390408208) (lf 63225610018867) (lf 63225610018867)) (node (lf 16711950551) (lf 7516717108) (lf 16711950551) (lf 16711950551)) (node (lf 16846119099) (lf 1044940127917113380) (lf 16846119099) (lf 16846119099))) (node (node (lf 1253401) (lf 918820090991370268) (lf 7231925408891845099558) (lf 1253401)) (node (lf 11511308769138242387992) (lf 963853888912785432) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 942181) (lf 102262098165818) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 945860937725395004) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 136352529055796) (lf 1044956072177893432) (lf 121506840682645)) (node (lf 614467) (lf 85766739230748) (lf 614467) (lf 614467)) (node (lf 16712016103) (lf 8043708269816829296716) (lf 16712016103) (lf 16712016103)) (node (lf 3326259) (lf 990873291008933896) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 8560090965708674318344) (lf 77978150488493595035746308)) (node (lf 188431) (lf 1008913531397734458) (lf 990900782826569796) (lf 188431)) (node (lf 98530627489893313900199942) (lf 85766739329052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 9298167932724164952142) (lf 1941613) (lf 1941613))) (node (node (lf 10268778631) (lf 3309929) (lf 8707709956493916209164) (lf 10268778631)) (node (lf 12416508041) (lf 83567715745808) (lf 12416508041) (lf 12416508041)) (node (lf 16040714443) (lf 112155286896686) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 945832893937762316) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 113260637044752) (lf 1044956069761974292) (lf 10403094675)) (node (lf 33538661834789) (lf 7516782608) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407855819) (lf 1117005965339246644) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980353213) (lf 860288695306485802) (lf 16980353213) (lf 16980353213))) (node (node (lf 10268876937) (lf 4832215075) (lf 8560172049193664806954) (lf 10268876937)) (node (lf 102816351084699) (lf 1008889885857677336) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 112157702848576) (lf 1990819) (lf 1990819)) (node (lf 3227925) (lf 909835982755938374) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3195211) (lf 8707709954294892953608) (lf 1089541)) (node (lf 2214830105) (lf 123158389325888) (lf 1062970471895367754) (lf 2214830105)) (node (lf 50033081294923) (lf 918820093407363100) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980484301) (lf 860264503768612872) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476885643) (lf 3375481) (lf 6125057704176870785044) (lf 11476885643)) (node (lf 12550758539) (lf 85769423388688) (lf 12550758539) (lf 12550758539)) (node (lf 5839151123) (lf 136347495825454) (lf 5839151123) (lf 5839151123)) (node (lf 1693423836756623416) (lf 882810540257738772) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 3556974613) (lf 89620398735384) (lf 7231952429390097743908) (lf 3556974613)) (node (lf 65424767508519) (lf 136347495825424) (lf 65424767508519) (lf 65424767508519)) (node (lf 139103053652125) (lf 837769591081353270) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056439) (lf 882810542271004722) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 136347495456814) (lf 990899682106966066) (lf 10537361547)) (node (lf 68723839311925) (lf 918817894384107544) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876133) (lf 136347495825472) (lf 1876133) (lf 1876133)) (node (lf 3490079) (lf 1044950575089516626) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3277139) (lf 7231790286609372577804) (lf 13221601413)) (node (lf 319523) (lf 138546787188803) (lf 319523) (lf 319523)) (node (lf 8043708269824413548682) (lf 4295393326) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657395039200706664) (lf 882780300131205128) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10537246853) (lf 3383707) (lf 7231925398996240449556) (lf 10537246853)) (node (lf 1941693) (lf 102258474123280) (lf 1941693) (lf 1941693)) (node (lf 22817570836) (lf 963872580610506804) (lf 22817570836) (lf 22817570836)) (node (lf 8389615675) (lf 860290893927120932) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838659603) (lf 89620667023388) (lf 8560172045895129923620) (lf 5838659603)) (node (lf 35737953558581) (lf 918817891967942680) (lf 35737953558581) (lf 35737953558581)) (node (lf 193520556818464) (lf 9150503894947532996662) (lf 193520556818464) (lf 193520556818464)) (node (lf 8657969217) (lf 909832140437930040) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478020867438799962132) (lf 113262784528436) (lf 990899682509619256) (lf 10478020867438799962132)) (node (lf 1564859) (lf 837755296490569756) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 117655261069384) (lf 15503777959) (lf 15503777959)) (node (lf 3260715) (lf 7305541231908302716936) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 6936777489418304241676) (lf 11208351879)) (node (lf 30239724199943) (lf 1008926176385433690) (lf 30239724199943) (lf 30239724199943)) (node (lf 121509793849485) (lf 918836583665713198) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980582643) (lf 860278797688422412) (lf 16980582643) (lf 16980582643))) (node (node (lf 9346855575561) (lf 83567380201488) (lf 7453331363877431509012) (lf 9346855575561)) (node (lf 63225610002451) (lf 102259413696528) (lf 63225610002451) (lf 63225610002451)) (node (lf 16644833494) (lf 113254932742196) (lf 16644833494) (lf 16644833494)) (node (lf 1711438235534573676) (lf 860280998456541222) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 31338296188949) (lf 1008895937198424092) (lf 7453331373773036159014) (lf 31338296188949)) (node (lf 16711622809) (lf 1134990677303001112) (lf 16711622809) (lf 16711622809)) (node (lf 876611) (lf 9150503897146556252218) (lf 876611) (lf 876611)) (node (lf 3482023) (lf 1044940129527726140) (lf 3482023) (lf 3482023))) (node (node (lf 121508719730837) (lf 837769597188259894) (lf 7453367414664683094076) (lf 121508719730837)) (node (lf 1663171) (lf 981870486713958428) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 963882477960216652) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 6936714436824497684488) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 7305739390291907379208) (lf 1335429)) (node (lf 1319067) (lf 10939334720) (lf 990907379896434756) (lf 1319067)) (node (lf 127008023109831) (lf 1116978477548437532) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722662989) (lf 9298167937122211463254) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1006739467) (lf 3244397) (lf 990899679556829196) (lf 1006739467)) (node (lf 1908901) (lf 981868287690473488) (lf 1908901) (lf 1908901)) (node (lf 16040714383) (lf 138546787188782) (lf 16040714383) (lf 16040714383)) (node (lf 16712130743) (lf 1044912086343999500) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 123156241842192) (lf 6936723459416915230756) (lf 14161207443)) (node (lf 33538930286613) (lf 981896874993221648) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675162) (lf 1117010363385823284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 882798991828877354) (lf 1056879) (lf 1056879))) (node (node (lf 12416393353) (lf 113254932529187) (lf 1062970469747884074) (lf 12416393353)) (node (lf 9224227824150620029098) (lf 918817891968155672) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 1008919572671742016) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 1044943978019749958) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 8707745983091911983112) (lf 4630585349)) (node (lf 2214797329) (lf 136350381572160) (lf 1062977070173093992) (lf 2214797329)) (node (lf 99740291233317385855918146) (lf 8265069172313467502620) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211023) (lf 860277697908342792) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3506553) (lf 7231862348601457147924) (lf 1155085)) (node (lf 1548459) (lf 100059182383120) (lf 1548459) (lf 1548459)) (node (lf 102158438020456222074355730) (lf 100059853537332) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2040055) (lf 909808494965243924) (lf 2040055) (lf 2040055))) (node (node (lf 86321931657349) (lf 107212584845336) (lf 8560118002699601379364) (lf 86321931657349)) (node (lf 65424633258007) (lf 6715317487938654404632) (lf 65424633258007) (lf 65424633258007)) (node (lf 1135028616763637916) (lf 100060390490166) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023615) (lf 909824987639660594) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 102265520603188) (lf 1062970470284754994) (lf 14698111123)) (node (lf 11658900734477227950108) (lf 8043708241229526974488) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7047274567) (lf 963882476215304264) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 127558114336872) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 8707529812508821061644) (lf 7231862348606289805445)) (node (lf 1368227) (lf 1008918479804039244) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 117653515960366) (lf 1679437) (lf 1679437)) (node (lf 8255332435) (lf 945860934235734024) (lf 8255332435) (lf 8255332435))) (node (node (lf 918820095354028164) (lf 10939293712) (lf 8560090972305744085012) (lf 918820095354028164)) (node (lf 25841409253391) (lf 113254932578320) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248573974) (lf 1116994970222805044) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 891817740586237988) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282175639) (lf 837759151358033948) (lf 990902979702374436) (lf 12282175639)) (node (lf 66524816023607) (lf 1116976278525034520) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843421) (lf 1135007169977909302) (lf 1843421) (lf 1843421)) (node (lf 17249018081) (lf 1044940129259290680) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 123156241842228) (lf 990900782021263416) (lf 86322065875085)) (node (lf 11806208975238779568160) (lf 927827290380156956) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129454243913) (lf 1135026961187029064) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408175) (lf 8707493781512778776584) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 8707664920497642422284) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 123156241973344) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758931085) (lf 102262098051118) (lf 13758931085) (lf 13758931085)) (node (lf 16913465586) (lf 801717705861644300) (lf 16913465586) (lf 16913465586))) (node (node (lf 1224996691971784716) (lf 10939121680) (lf 7305793440084505690132) (lf 1224996691971784716)) (node (lf 92487031301390908245950482) (lf 4832362512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16644833432) (lf 7516782644) (lf 16644833432) (lf 16644833432)) (node (lf 1711436586065690684) (lf 882810541465698342) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10330428900450345598996) (lf 1116978477548462108) (lf 8707745999584586399782) (lf 10330428900450345598996)) (node (lf 67624059232307) (lf 7600878297068635340824) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925349) (lf 1135009369001164858) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 891820484734795844) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939732) (lf 107214598111286) (lf 990900782289698876) (lf 8117414157133615939732)) (node (lf 6778593349) (lf 1134992876326256668) (lf 6778593349) (lf 6778593349)) (node (lf 8255266859) (lf 9150566957436944203852) (lf 8255266859) (lf 8255266859)) (node (lf 3277113) (lf 990882087102087176) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 7231889363602151653384) (lf 155653)) (node (lf 270359) (lf 100066497790006) (lf 990907379359563836) (lf 270359)) (node (lf 125358017388738) (lf 837755296893321244) (lf 125358017388738) (lf 125358017388738)) (node (lf 15906726059) (lf 8043744299713359953998) (lf 15906726059) (lf 15906726059))) (node (node (lf 13745036271621) (lf 3195235) (lf 8560117989505461846028) (lf 13745036271621)) (node (lf 1035927981061849222) (lf 138549404860528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 113254932676654) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147507) (lf 882810539720867852) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422724115) (lf 100066497314832) (lf 8707745989688981749780) (lf 3422724115)) (node (lf 1089973376620322978) (lf 123151745286160) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12765696389844702937114) (lf 1008918473160097844) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 139105067049149) (lf 945847187588923430) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101715094462613) (lf 107214597963822) (lf 7231952432688632627242) (lf 101715094462613)) (node (lf 67623924883483) (lf 837753097870065688) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990887) (lf 119852807815232) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 120959433957444) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3162439) (lf 8707691939896383438856) (lf 1597575)) (node (lf 1269903) (lf 113260637044800) (lf 8707908145663846449220) (lf 1269903)) (node (lf 1035941177349128326) (lf 1008892084880998428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314408012) (lf 105013293342740) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5033517067) (lf 3408241) (lf 990902978091761676) (lf 5033517067)) (node (lf 15637880969) (lf 85764994203664) (lf 15637880969) (lf 15637880969)) (node (lf 1687756) (lf 1135020364117164078) (lf 1687756) (lf 1687756)) (node (lf 16577650871) (lf 860278798225293332) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 878287699444989976) (lf 6789203550022498926628) (lf 1220629)) (node (lf 11363464594523139899412) (lf 981902372551442448) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 123709890977949) (lf 123152819290164) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 120957688340522) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 123151745138723) (lf 8707691962986127622194) (lf 3959660571)) (node (lf 35738222026805) (lf 83570400493592) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906709733) (lf 1117010363385823296) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 120959836610634) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 8560235080896750436360) (lf 4630683653)) (node (lf 6510092321) (lf 138551552344128) (lf 6510092321) (lf 6510092321)) (node (lf 120410416455883) (lf 9150593952646429409308) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407344877774) (lf 765686709819359240) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9887797105876965343236) (lf 3391869) (lf 6567788569145960087572) (lf 9887797105876965343236)) (node (lf 12684976269) (lf 113254932529168) (lf 12684976269) (lf 12684976269)) (node (lf 1089988771729391762) (lf 100063074762804) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039993) (lf 1062954525352886292) (lf 2039993) (lf 2039993))) (node (node (lf 85771907383428) (lf 963877532842246168) (lf 990895283120865316) (lf 85771907383428)) (node (lf 135801968418983) (lf 702645112269930520) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 1116992771199598646) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 1062947375842844722) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 4496818228) (lf 7748479288848530505784) (lf 1286173)) (node (lf 16980091037) (lf 1008889886931681304) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 1135019264605519944) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 1062977062656868447) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3473751) (lf 8707601870102859120652) (lf 2617368583)) (node (lf 1315106070263537698) (lf 113262784806990) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1495254455082893380) (lf 138546787024942) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1990867) (lf 1044909887320743944) (lf 1990867) (lf 1990867))) (node (node (lf 5301739535) (lf 10939293760) (lf 7453313349478921994260) (lf 5301739535)) (node (lf 11142328850567594819598) (lf 136347495333904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430036119) (lf 117653516058676) (lf 14430036119) (lf 14430036119)) (node (lf 16846315707) (lf 945846088077295652) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 89620667236380) (lf 6789167522324991524902) (lf 14429642887)) (node (lf 66524816023577) (lf 83567715975192) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843361) (lf 1116994970222854202) (lf 1843361) (lf 1843361)) (node (lf 3219847) (lf 891817742196850748) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730843) (lf 136347495333923) (lf 8707773031077955321912) (lf 121508719730843)) (node (lf 1597507) (lf 819740897712701468) (lf 1597507) (lf 1597507)) (node (lf 13282160193960349040712) (lf 138546787516488) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195187) (lf 7231790284410349322248) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 6936777487219280986120) (lf 155655)) (node (lf 221199) (lf 107214866546746) (lf 8707908141265799938108) (lf 221199)) (node (lf 1630279) (lf 837755300114546716) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 9298122896727891165262) (lf 16846250155) (lf 16846250155))) (node (node (lf 9740205138888510980100) (lf 3178857) (lf 7748479264659274694668) (lf 9740205138888510980100)) (node (lf 1515687) (lf 819738698689216528) (lf 1515687) (lf 1515687)) (node (lf 12322920488879339945998) (lf 7516717102) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896983) (lf 909832137485139980) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570256915) (lf 13086752784) (lf 8560199058696801173524) (lf 5570256915)) (node (lf 33538930286643) (lf 112155286896656) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003542139083) (lf 963883575726948404) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224522429) (lf 1062954526560845862) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88520954912905) (lf 10939269166) (lf 8707709972986590625834) (lf 88520954912905)) (node (lf 103916399648923) (lf 918817891968090136) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 138546787188800) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 1062957277017636932) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3293511) (lf 7748479262460251439112) (lf 1335443)) (node (lf 1564823) (lf 119857706909760) (lf 8707908146763358076998) (lf 1564823)) (node (lf 57729259986953) (lf 7896125283639350624284) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726093) (lf 105015977697340) (lf 15906726093) (lf 15906726093))) (node (node (lf 13624254603) (lf 3506545) (lf 1044956069225103372) (lf 13624254603)) (node (lf 58827831894059) (lf 85766739034128) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 123152819290158) (lf 1728595) (lf 1728595)) (node (lf 70926621024313) (lf 860288693830090772) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 29139004497941) (lf 107212584681496) (lf 8560090981101837107236) (lf 29139004497941)) (node (lf 31339772796951) (lf 1008926169741606928) (lf 31339772796951) (lf 31339772796951)) (node (lf 139103322218701) (lf 138546787516468) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105591) (lf 860288695843356722) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 10939662382) (lf 8707709977384637136946) (lf 6107389979)) (node (lf 68723570860085) (lf 7896125281440327368728) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941733) (lf 123152819290176) (lf 1941733) (lf 1941733)) (node (lf 3359007) (lf 1062960575552520266) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 6051198665889813790732) (lf 13221568645)) (node (lf 123156108116120) (lf 10939662408) (lf 123156108116120) (lf 123156108116120)) (node (lf 120410282221707) (lf 9298275991627431346204) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657386792662171752) (lf 828737104602660872) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537246859) (lf 3506557) (lf 6789167512429386874900) (lf 10537246859)) (node (lf 1351821) (lf 136347495284752) (lf 1351821) (lf 1351821)) (node (lf 22817685572) (lf 102259413696564) (lf 22817685572) (lf 22817685572)) (node (lf 8389615731) (lf 860280998322323492) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691192343) (lf 107212585173016) (lf 7453367401470543560740) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 837753097467314200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 1135007169977581622) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 882806688410271800) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537319477269) (lf 13086818356) (lf 7305793459875714990136) (lf 33537319477269)) (node (lf 516155) (lf 1134990677303492632) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 1117005965339246664) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 6789032397843495747592) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 7231889365801174908940) (lf 10134560903)) (node (lf 1351813) (lf 117658683834454) (lf 1351813) (lf 1351813)) (node (lf 15906480331) (lf 1116992771199516718) (lf 15906480331) (lf 15906480331)) (node (lf 16846315731) (lf 666609717040283660) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 123158389325859) (lf 8707691946493453205524) (lf 13892706443)) (node (lf 63225878454323) (lf 100063074762768) (lf 63225878454323) (lf 63225878454323)) (node (lf 15101255833) (lf 136347495432244) (lf 15101255833) (lf 15101255833)) (node (lf 9298289549712696230074) (lf 1044925280483532836) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13745439023113) (lf 927831143905607708) (lf 6936804525309719674918) (lf 13745439023113)) (node (lf 12416639129) (lf 1008889885857579032) (lf 12416639129) (lf 12416639129)) (node (lf 876647) (lf 1135009369000837178) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 120959098388540) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 138546787024931) (lf 1062970470687408184) (lf 121506840682637)) (node (lf 680003) (lf 918820090991247388) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 8265069198701746569292) (lf 16712016101) (lf 16712016101)) (node (lf 3375413) (lf 8559955857719852957704) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 8707664918298619166728) (lf 1106053)) (node (lf 778263) (lf 102265521045562) (lf 8707755023276515573828) (lf 778263)) (node (lf 98531217785703672605851654) (lf 918820090991345692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930667) (lf 1117005965339525198) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10268778629) (lf 3342697) (lf 7305793435686459179020) (lf 10268778629)) (node (lf 15637733513) (lf 918817891967762448) (lf 15637733513) (lf 15637733513)) (node (lf 13893197967) (lf 113254932742190) (lf 13893197967) (lf 13893197967)) (node (lf 16712130803) (lf 120959097995276) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 117660831105040) (lf 1062970468271489044) (lf 12013707411)) (node (lf 33538661834773) (lf 136347495497744) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410684874907) (lf 1135020364117164084) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513899808129212) (lf 828755796300333098) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12416393365) (lf 4832387118) (lf 8560181056392919564330) (lf 12416393365)) (node (lf 138001260109995) (lf 83570400428056) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 1117004865827602496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 945864779774967878) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3244363) (lf 7748515291257270468616) (lf 872488965)) (node (lf 2214830097) (lf 10939662400) (lf 8707908148962381332554) (lf 2214830097)) (node (lf 58829174317131) (lf 9150503880653881835548) (lf 58829174317131) (lf 58829174317131)) (node (lf 1135037413930598604) (lf 630578720997998600) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624369291) (lf 3424633) (lf 6567779561946705330196) (lf 13624369291)) (node (lf 15772115115) (lf 1116978477548142608) (lf 15772115115) (lf 15772115115)) (node (lf 7718199315) (lf 138546787516462) (lf 7718199315) (lf 7718199315)) (node (lf 1693419988264484920) (lf 882786897200971796) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 3557007381) (lf 83567380529176) (lf 7305739405685070168100) (lf 3557007381)) (node (lf 65424767508503) (lf 138546787516432) (lf 65424767508503) (lf 65424767508503)) (node (lf 1135030266232520908) (lf 7527109351664846848054) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056431) (lf 882803389875388466) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 100066497314868) (lf 8560172053591711318066) (lf 12550643867)) (node (lf 68723839311901) (lf 9150503878454858579992) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369543845) (lf 138546787516480) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 1044950569250971730) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3293523) (lf 7453151215494289850380) (lf 11074183301)) (node (lf 352291) (lf 138551552344136) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 4832264238) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 891817738707189768) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093893) (lf 3473791) (lf 7305712375291212873748) (lf 112710479093893)) (node (lf 1941645) (lf 4295393296) (lf 1941645) (lf 1941645)) (node (lf 1761367) (lf 981886979388424244) (lf 1761367) (lf 1761367)) (node (lf 8255332443) (lf 882810541331480612) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838921751) (lf 89620667072540) (lf 8707745998485074772004) (lf 5838921751)) (node (lf 31339772813337) (lf 927825091356901400) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585337444088922144) (lf 8265123229802647207990) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657838145) (lf 945860937456959544) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478020867438799962124) (lf 117660831105076) (lf 8560172056890246201400) (lf 10478020867438799962124)) (node (lf 1564855) (lf 85766202310684) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 1135024762163740744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 7748263089678137262088) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 7231925394598193938444) (lf 13355835527)) (node (lf 56628540203047) (lf 119857707090010) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886871693) (lf 927843783054671918) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980582629) (lf 747674510333100044) (lf 16980582629) (lf 16980582629))) (node (node (lf 18143082815497) (lf 107212584452112) (lf 990895282047123476) (lf 18143082815497)) (node (lf 63225878437907) (lf 1008908577555300368) (lf 63225878437907) (lf 63225878437907)) (node (lf 15034138776) (lf 117653516124212) (lf 15034138776) (lf 15034138776)) (node (lf 14020102025499227553852) (lf 860285396503117862) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 31337759285257) (lf 1008913529384468508) (lf 8560136018197622521894) (lf 31337759285257)) (node (lf 136351858475160) (lf 819738699360550936) (lf 136351858475160) (lf 136351858475160)) (node (lf 942115) (lf 7896134307331279798330) (lf 942115) (lf 942115)) (node (lf 3383707) (lf 1062954528037240892) (lf 3383707) (lf 3383707))) (node (node (lf 121508719730829) (lf 878304194132918326) (lf 990899682778054716) (lf 121508719730829)) (node (lf 1728707) (lf 1008892084880834588) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 9150548943038434689100) (lf 8255283307) (lf 8255283307)) (node (lf 3506487) (lf 7231862342004387381256) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 7453313342881852227592) (lf 1597573)) (node (lf 1319063) (lf 4832387136) (lf 8560235113882099269700) (lf 1319063)) (node (lf 118211393151111) (lf 1134992876326354972) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930637) (lf 1008926170815397978) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1812045835) (lf 3309933) (lf 8560172032700990390284) (lf 1812045835)) (node (lf 15637717129) (lf 1008889885857349648) (lf 15637717129) (lf 15637717129)) (node (lf 131405532684431) (lf 1008918473160097838) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880279) (lf 1062954524816015372) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 123158389325840) (lf 7231871364596804927524) (lf 12013756563)) (node (lf 31339638464533) (lf 112157702848528) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029609626) (lf 1135024762163740724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 891817740988891178) (lf 1056863) (lf 1056863))) (node (node (lf 6789122479188201341064) (lf 113260637044782) (lf 6936804531906789441586) (lf 6789122479188201341064)) (node (lf 9224227824150620029082) (lf 927825091357114392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258149) (lf 113257214492736) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 1044943972181205062) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 7748524298456525225992) (lf 1409392645)) (node (lf 4362346521) (lf 136347495456832) (lf 4362346521) (lf 4362346521)) (node (lf 99739700883462732043010058) (lf 8043744272225569259548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210991) (lf 738665112055087112) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 3539321) (lf 7305649324896429572116) (lf 15944059559947)) (node (lf 1400973) (lf 102258474074128) (lf 1400973) (lf 1400973)) (node (lf 120410953375891) (lf 100060390408244) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130793) (lf 120959098060820) (lf 16712130793) (lf 16712130793))) (node (node (lf 702645114753925252) (lf 918823944382414872) (lf 8707691955289546227748) (lf 702645114753925252)) (node (lf 93696104730989123407855638) (lf 702645109048705048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232406172) (lf 918834384642506806) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1958111) (lf 120959098306610) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 102259078152244) (lf 8707908135768241799218) (lf 12550627467)) (node (lf 11658900736126696718364) (lf 8265069170114444247064) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7047274535) (lf 981896874993221704) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 127558113624159) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3473749) (lf 6789140486433576091660) (lf 1105927)) (node (lf 1400995) (lf 981897979403911246) (lf 1400995) (lf 1400995)) (node (lf 59928551710789) (lf 119852807651374) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255332403) (lf 945830694914506760) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 107212584542232) (lf 8707664924895688933396) (lf 1171471)) (node (lf 61026049810471) (lf 117653515960336) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134471) (lf 1135009369000722484) (lf 14430134471) (lf 14430134471)) (node (lf 16980599019) (lf 891802892548751396) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429659287) (lf 85766202220572) (lf 990907377748951076) (lf 14429659287)) (node (lf 66524279136281) (lf 1134990677302951960) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101304993) (lf 102259413745722) (lf 15101304993) (lf 15101304993)) (node (lf 141304157634784) (lf 1044936275599810616) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 103914386186389) (lf 123158389325876) (lf 8560181064089500958776) (lf 103914386186389)) (node (lf 11806492703664705601592) (lf 1008892084880785436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642341) (lf 123152819290184) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 6051198663690790535176) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 6936804511016068513804) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 123158389456992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906611405) (lf 1116994970222805038) (lf 15906611405) (lf 15906611405)) (node (lf 16644980964) (lf 860288693293219852) (lf 16644980964) (lf 16644980964))) (node (node (lf 1224996691971784712) (lf 13086605328) (lf 7453367392674450538516) (lf 1224996691971784712)) (node (lf 92487031319405306755432466) (lf 112155286831120) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 136347495497780) (lf 1794139) (lf 1794139)) (node (lf 1711438235534458940) (lf 882796792805621798) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 10330428896601853558792) (lf 1134996726765027356) (lf 8707773021182350671910) (lf 10330428896601853558792)) (node (lf 33539064422427) (lf 8264961083723387158552) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990885) (lf 9298276008120105762874) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 909834889686761540) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939724) (lf 963877534855512118) (lf 8560181066288524214332) (lf 8117414157133615939724)) (node (lf 4899512325) (lf 6863008536317934354460) (lf 4899512325) (lf 4899512325)) (node (lf 7181262891) (lf 9150593979034708475980) (lf 7181262891) (lf 7181262891)) (node (lf 3309881) (lf 8560027915313891016712) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 286725) (lf 3244349) (lf 7305676339897124077576) (lf 286725)) (node (lf 270351) (lf 107214598438966) (lf 8560235109484052758588) (lf 270351)) (node (lf 1026932878448541828) (lf 837755297430192156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943819) (lf 8265105228598277226574) (lf 16040943819) (lf 16040943819))) (node (node (lf 40133315338245) (lf 3228003) (lf 8707691942095406694412) (lf 40133315338245)) (node (lf 1368229) (lf 702645106632753168) (lf 1368229) (lf 1368229)) (node (lf 1695823) (lf 117653516058670) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 882782499154460684) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 107214597963792) (lf 7748524305053594992660) (lf 5570207763)) (node (lf 1089971177395601554) (lf 7516717072) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439179) (lf 112157702848564) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050861) (lf 120959098208294) (lf 17249050861) (lf 17249050861))) (node (node (lf 10268893333) (lf 102265520603182) (lf 990893084500230186) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 9150422813661565763608) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 123151745351744) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 120959433171012) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1204363) (lf 3211591) (lf 7231970428395444469768) (lf 1204363)) (node (lf 1564827) (lf 113262784528448) (lf 8707773038774536716358) (lf 1564827)) (node (lf 1035945575395639430) (lf 85769423749148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590604) (lf 105014367084580) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9597722763) (lf 3441009) (lf 8707773006888699510796) (lf 9597722763)) (node (lf 1044936279761125512) (lf 85765396856848) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15034073292) (lf 1008923970718318638) (lf 15034073292) (lf 15034073292)) (node (lf 9150697582724241866934) (lf 860280997248581652) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677893651) (lf 89620398587928) (lf 6936777502612443775012) (lf 1677893651)) (node (lf 11363464596172608667668) (lf 117655261069328) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 139103053766861) (lf 1117015860944044084) (lf 139103053766861) (lf 139103053766861)) (node (lf 974943) (lf 1044940128319766570) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 123156241842222) (lf 7231970451485188653106) (lf 6107144219)) (node (lf 35738222026781) (lf 1116976278525247512) (lf 35738222026781) (lf 35738222026781)) (node (lf 1908965) (lf 1135024762163740736) (lf 1908965) (lf 1908965)) (node (lf 3473693) (lf 120959835824202) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 1044956068956667912) (lf 4630814725)) (node (lf 10805813401) (lf 117660831105096) (lf 10805813401) (lf 10805813401)) (node (lf 129206509478091) (lf 9298167905236374257692) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856946281) (lf 860285394489851912) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797112474236461066) (lf 3416479) (lf 6936723450620822208532) (lf 9887797112474236461066)) (node (lf 15906349227) (lf 117653515911184) (lf 15906349227) (lf 15906349227)) (node (lf 1089990970752647314) (lf 1116992771199516724) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17249018089) (lf 1062930883168428052) (lf 17249018089) (lf 17249018089))) (node (node (lf 85772108734596) (lf 981891931351760920) (lf 8560136017098110894116) (lf 85772108734596)) (node (lf 7010591510958326464662) (lf 9150287705672744402968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 1135007169977516086) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 860290895269298232) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944730714125) (lf 13086752820) (lf 990895284463042616) (lf 15944730714125)) (node (lf 138551150198940) (lf 9150593950447406153752) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577798375) (lf 963883575726948424) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 5460866824533992112136) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617434119) (lf 3490135) (lf 6936723446222775697420) (lf 2617434119)) (node (lf 1315106069256880132) (lf 1135020366734786638) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1495254455082844172) (lf 100059853537326) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1990835) (lf 1062954524547579912) (lf 1990835) (lf 1990835))) (node (node (lf 3154239499) (lf 13086818339) (lf 7748461254658811691028) (lf 3154239499)) (node (lf 1466419) (lf 138546787024912) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 119852807749684) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 120959098191908) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 107212853280796) (lf 6936741474914936373286) (lf 14429905047)) (node (lf 11511308765289750364184) (lf 918817891967991832) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 843877) (lf 1135009369000771642) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 909832140706365500) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 136350381572148) (lf 990907379091128376) (lf 88521223348365)) (node (lf 565315) (lf 837755296490618908) (lf 565315) (lf 565315)) (node (lf 13282196222757368004680) (lf 1135043453861691464) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227955) (lf 7305577260705321746440) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 7231925392399170682888) (lf 155659)) (node (lf 516123) (lf 927843788759089210) (lf 7453376426261984362564) (lf 516123)) (node (lf 47834058006599) (lf 9150422815860589019164) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 8265123242996786741326) (lf 15772246187) (lf 15772246187))) (node (node (lf 9740205143286557491204) (lf 3211625) (lf 990895281510252556) (lf 9740205143286557491204)) (node (lf 1368201) (lf 837753097467133968) (lf 1368201) (lf 1368201)) (node (lf 12322920488879339913230) (lf 136347495432238) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896951) (lf 909804096918732812) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570453523) (lf 13086818320) (lf 8707773011286746021908) (lf 5570453523)) (node (lf 31339638579237) (lf 113254932742160) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733373595) (lf 1008919572671742004) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980484317) (lf 1062940778773078054) (lf 16980484317) (lf 16980484317))) (node (node (lf 101715631349909) (lf 4496818222) (lf 7305793452179133595690) (lf 101715631349909)) (node (lf 138001394393267) (lf 927825091357048856) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 963882476215304256) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 1062957271447494724) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597587) (lf 3342663) (lf 990895281241817096) (lf 1597587)) (node (lf 1564815) (lf 119859854393408) (lf 8707809069770579001418) (lf 1564815)) (node (lf 57729259970569) (lf 8043699236229295472668) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484325) (lf 107764958093380) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 3539313) (lf 1062970467734618124) (lf 11476787339)) (node (lf 10994736874783047434250) (lf 918820090991050768) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107619411) (lf 1117015860944044078) (lf 6107619411) (lf 6107619411)) (node (lf 1693423836756623464) (lf 860290892853379092) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1946361877) (lf 878304192119652376) (lf 8707664933691781955620) (lf 1946361877)) (node (lf 65424767508531) (lf 1117015860944044048) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709890863261) (lf 1135043453861691444) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105583) (lf 828760194346844210) (lf 2105583) (lf 2105583))) (node (node (lf 85232590957988797898440714) (lf 13087146030) (lf 7305793456577180106802) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 8043699234030272217112) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676933) (lf 1117015860944044096) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 1062960569982378058) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3195219) (lf 6789068428839538032652) (lf 10000375941)) (node (lf 1335331) (lf 13087146056) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 100059182432302) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723052) (lf 860290892048072712) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 112710479093899) (lf 3539325) (lf 6936741465019331723284) (lf 112710479093899)) (node (lf 1941669) (lf 138546786975760) (lf 1941669) (lf 1941669)) (node (lf 186922480205844) (lf 918836583665713204) (lf 186922480205844) (lf 186922480205844)) (node (lf 8389615723) (lf 860285396368900132) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838675991) (lf 1116976278524944408) (lf 7748515306650433257508) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 83567179055128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 7896125297933001785398) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 891817741928415288) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537050976269) (lf 112161125400628) (lf 7453367412465659838520) (lf 33537050976269)) (node (lf 516151) (lf 9298275989428408090648) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 981902372551442504) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 6936606350433440595976) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 8707628891700623392780) (lf 11208302727)) (node (lf 1876133) (lf 117660831318102) (lf 1876133) (lf 1876133)) (node (lf 13758980237) (lf 102258876825646) (lf 13758980237) (lf 13758980237)) (node (lf 16846315699) (lf 860277698176778252) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 83565232717840) (lf 7231970434992514236436) (lf 13892706439)) (node (lf 32439284424723) (lf 1116992771199516688) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711868569) (lf 138546787123252) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 1062954526426628132) (lf 2072701) (lf 2072701))) (node (node (lf 31337759301653) (lf 981874339434151964) (lf 7231952430489609371686) (lf 31337759301653)) (node (lf 16711622839) (lf 83570400329752) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 7896125300132025040954) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 120958896300092) (lf 3326211) (lf 3326211))) (node (node (lf 121508719763613) (lf 138549404860468) (lf 8707908139066776682552) (lf 121508719763613)) (node (lf 1614019) (lf 927827290380206108) (lf 1614019) (lf 1614019)) (node (lf 136355080093924) (lf 8043744298613848326220) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424565) (lf 8707529810309797806088) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 6936804508817045258248) (lf 1138821)) (node (lf 778255) (lf 1116994973108994106) (lf 990902981849858116) (lf 778255)) (node (lf 98531217821732469624815622) (lf 1008892084880932892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722712141) (lf 8265123247394833252438) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 83572078723204) (lf 3178861) (lf 7453367388276404027404) (lf 83572078723204)) (node (lf 1515685) (lf 927825091356721168) (lf 1515685) (lf 1515685)) (node (lf 16040714439) (lf 123151745351726) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 120955675074572) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 119857706909712) (lf 8707908119275567382548) (lf 14161191059)) (node (lf 29140480991253) (lf 138546787188752) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 1008923970718318644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 860290894329774122) (lf 1056891) (lf 1056891))) (node (node (lf 10805780617) (lf 13086818350) (lf 990902980105027626) (lf 10805780617)) (node (lf 138001260109979) (lf 1116976278525181976) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 1135019264605519936) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 120959568175174) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 990899679288393736) (lf 1409359877)) (node (lf 4362346525) (lf 13087146048) (lf 1044956073922723922) (lf 4362346525)) (node (lf 58829979639883) (lf 9298077833243826683932) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 860268901815189512) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3449251) (lf 6789140490831622602772) (lf 13624500363)) (node (lf 1053944578863022218) (lf 1134992876326060048) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618214931) (lf 1135043453861691438) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259417144) (lf 891794096455729172) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 83417800140907063963435012) (lf 107212584779800) (lf 7748461263454904713252) (lf 83417800140907063963435012)) (node (lf 30239992635415) (lf 702645107840745496) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008927827197264028) (lf 837769593765707830) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056383) (lf 891817741525762098) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 100060054863924) (lf 8707746006181656166450) (lf 14698127515)) (node (lf 68723570810909) (lf 9298077831044803428376) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 1135043453861691456) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 1062964973599031378) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 990873291277369356) (lf 13221666949)) (node (lf 417827) (lf 981896882039767116) (lf 417827) (lf 417827)) (node (lf 8634058123378647646346) (lf 112155286732846) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986896979) (lf 909832137216704520) (lf 7986896979) (lf 7986896979))) (node (node (lf 13758472325) (lf 3506559) (lf 7453286327881157722132) (lf 13758472325)) (node (lf 12684927117) (lf 4832264208) (lf 12684927117) (lf 12684927117)) (node (lf 12617996332616565440534) (lf 1008908577555300404) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255332411) (lf 882795693293994020) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268893331) (lf 107212853116956) (lf 990900780679086116) (lf 10268893331)) (node (lf 66524279136309) (lf 1008889885857529880) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585337444088922144) (lf 9150593966940080570422) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050873) (lf 120959098355768) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478020865789331144716) (lf 119857706909748) (lf 8707746009480191049784) (lf 10478020865789331144716)) (node (lf 35738222010401) (lf 85766739181596) (lf 35738222010401) (lf 35738222010401)) (node (lf 1908841) (lf 1008926169741606984) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 990868892962357256) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 7453286323483111211020) (lf 11208417415)) (node (lf 10846928735012479320070) (lf 119859854573658) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14832738501) (lf 963872580610506798) (lf 14832738501) (lf 14832738501)) (node (lf 138555110080740) (lf 860280996711710732) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 10035172900632860393480) (lf 89620666875920) (lf 8560136008302017871892) (lf 10035172900632860393480)) (node (lf 92484965266054652776169490) (lf 1116994970222805008) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 136354475983000) (lf 119852807815220) (lf 136354475983000) (lf 136354475983000)) (node (lf 1711438235534573628) (lf 860288695038050342) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 31338296188937) (lf 89620667564060) (lf 8707709970787567370278) (lf 31338296188937)) (node (lf 1531963) (lf 819738699897421848) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 9298167921729048674362) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 1062952873400983612) (lf 3178761) (lf 3178761))) (node (node (lf 6936696433977169445004) (lf 100066497396790) (lf 8560172059089269456956) (lf 6936696433977169445004)) (node (lf 1613893) (lf 85769423585308) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 9298122895628379537484) (lf 7315742795) (lf 7315742795)) (node (lf 3178809) (lf 7305649318299359805448) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 7748461248061741924360) (lf 1138823)) (node (lf 1319055) (lf 13086818368) (lf 8707809066472044118084) (lf 1319055)) (node (lf 127007486173319) (lf 918820090991411228) (lf 127007486173319) (lf 127007486173319)) (node (lf 110016824881924623630630988) (lf 9150593986731289870426) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2885787659) (lf 3342701) (lf 8707745985290935238668) (lf 2885787659)) (node (lf 1515657) (lf 83570400100368) (lf 1515657) (lf 1515657)) (node (lf 8781650092016033906830) (lf 1117004865827602478) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 1062926485121916940) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 10939662352) (lf 6789167521225479897124) (lf 14161240211)) (node (lf 33538661720085) (lf 963883575726948368) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 1008926169741606964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 909832139498405930) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 113254932701230) (lf 7231952437086679138354) (lf 1269787)) (node (lf 9224227824150619963546) (lf 963853888912949272) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693637) (lf 1117005965339246656) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 1062958376529264710) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 990900778800037896) (lf 2483134469)) (node (lf 6509830169) (lf 138546787123235) (lf 6509830169) (lf 6509830169)) (node (lf 99740291179273090748661770) (lf 8265105201110486532124) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 860278797419986952) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559941) (lf 3187075) (lf 990882087907393556) (lf 15944059559941)) (node (lf 1941675) (lf 4295344144) (lf 1941675) (lf 1941675)) (node (lf 133605361344659) (lf 918834384642424884) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130745) (lf 120956211945492) (lf 16712130745) (lf 16712130745))) (node (node (lf 702645114753925252) (lf 918841536568459288) (lf 7231970443788607258660) (lf 702645114753925252)) (node (lf 101717107957911) (lf 702645109585575960) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 927841584031465526) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 120958225211442) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 107214866432052) (lf 7231970454783723536440) (lf 14698111115)) (node (lf 12685107357) (lf 927825093638864920) (lf 12685107357) (lf 12685107357)) (node (lf 7986798663) (lf 1008918473160097864) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 129757137592428) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 7231862344203410636812) (lf 1543577607)) (node (lf 1466531) (lf 981897981551394894) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 123151745187886) (lf 42336231399437) (lf 42336231399437)) (node (lf 7718199347) (lf 120959097962504) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973579) (lf 10939293742) (lf 6936804515414115024916) (lf 1140973579)) (node (lf 11142112669538808283150) (lf 119852807651344) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16577650899) (lf 4832362548) (lf 16577650899) (lf 16577650899)) (node (lf 16980599003) (lf 909832139095752740) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 89620667170844) (lf 1044956070835716132) (lf 12282159251)) (node (lf 35737953542169) (lf 819738698689445912) (lf 35737953542169) (lf 35737953542169)) (node (lf 17248821469) (lf 918836583665762362) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 1062954527768805432) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 10939662388) (lf 8707755016679445807160) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 85769423536156) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454227529) (lf 1117015860944044104) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506479) (lf 6567707497755597504520) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122313) (lf 3514795) (lf 7231952416195958210572) (lf 1122313)) (node (lf 12282290311) (lf 1117015863829921888) (lf 12282290311) (lf 12282290311)) (node (lf 14832738445) (lf 1135009369000722478) (lf 14832738445) (lf 14832738445)) (node (lf 16913416420) (lf 828739303625916428) (lf 16913416420) (lf 16913416420))) (node (node (lf 1224996691971768328) (lf 10939170832) (lf 7748515297854340235284) (lf 1224996691971768328)) (node (lf 102816619585683) (lf 113254932676624) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072694811) (lf 138546787188788) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599021) (lf 891817740720455718) (lf 16980599021) (lf 16980599021))) (node (node (lf 10330428900450345598984) (lf 10939170862) (lf 6789203553321033809962) (lf 10330428900450345598984)) (node (lf 67624059232299) (lf 819738702581776408) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876163) (lf 112155286896704) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 909834883244310596) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 981891933365026870) (lf 990902981312987196) (lf 8117414155484147122316)) (node (lf 5167947781) (lf 819740898383806492) (lf 5167947781) (lf 5167947781)) (node (lf 16040960235) (lf 9298167931624653324364) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 6789149491433807593480) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p35283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91c0ce531387ea045c262520589964812988c6e107394c3e85f915d89964572986cd95186a0e9c6b9530b87ea1312933c5bb00c6179c04788930ef721cc3bd47d9a4ce1f62984c0e305c94c1e2e08659067215dc13e877111150e7e1e9839ea60b0f4c370839ea60706d40fe53018a624bfe29984aaa5fb1d0c37b52fb8b36179a97cc255013e0ac2852d0a521361174857528b813e118494552f78926116297acb8125ea4bdc65d8365198d4bde1ac835d19d94bd65c08b7116be0d6c5b152f380aa04f2978c7450ded4a2e1f585fd25164baa977c45f24454bb61e986630cce0e6a975c255014a0ac2410c87310411e5e4398796a5d31c4c33d52e7826a074a3e8c5431082211c46988ab0f0e219407d820509b51e3612187510a7e18f41e880e306ee21d443d88d311561eb43ec88d10f1a22a497282e501f603f43278651055216f4030809f006a17e42cc82b10faa1f4443988b10ed6221c3e380130aee09f40a8868f04321cac0cf86cb073d4b9631e83d101c60b8a971c7450da21874970c6f90c9e231446388a4a5bf1d241ef52dd8a7e1d442ab483781b2033441b807300614b6e2d085f904aa027c13582af254a1eda96cd2c10eae1d0296bc0a5055d1f8e45f87e2a5ab16543398634867b0f3c19e52d38ef22072956c3cb25594b4601d8400a59f02b422952cd901a4b2e46987d8a59314fc2ab81d1258f21dc3d2c8c70f494b1632892c3a4ce2102960c6dd0db6165295fc6070c894af60568454a577083407d52b98dbe14ac38a52b7834e141295ac63d0ca14ace0568456a56314fc12292ad0aae4abe40a887d90fe21f2956c24507c54aae36c81ad070d4aa62a483d30dd61d02953c67102420c1a100c6610b2a1a5c33e41ff83fe086c10052818aee4a0431342698b3a09a2951c5c300d2105a950d249011a4a7e3dc877991821de294dc04901b54a6624384a4a523226c3dd528d8ec2206a940c897117e220a132c25104c909ae128803f04d5490e2fb8622a29b17e4311511d8802189c40f889b9162226a3b6c8210eda429e3df9248a0df07c402780daa0d31a940b3834a9db302a476c506584a209aa418c831117e206a133c04104aa168c1334ed9803e005c0538097104f06340c182308907120c20547cb8cde1bac18447c581fa231446387888f2b1ef445087948f8720c445f877e8ecb1adc363c79f10fe22ea0a3c6df0a3505060a3801902811af62f786bd0d8e1d02314c3f30ec9189631485690c491d9630780b708a916ae08981110461001e01980e501c616ac0039277000e0b3401d8039254500262f392a90f85001e01d8039006a00cc003905f20ca11e493a4007806a1d943e2845b0012001c001847908d2429c15c906f0bfa4a323e2c03325561d9601d8035250116ae0718087010a039406e9069059a16ac3b2847b254d1d9601d8039254200ec01c803721763b5476c803325224a6c3e787650f8a209c9569299223a452c1f88837253d16ae3e583ef059a00cc23d85ab081520de0ed81e7019a08c408892428f970b3401d80390012000c94885f925361f543b688370f96116c237914c8f9700e401d82cd25224a6c3e787650f8a454c95792b10f95490e12d80db0062076c92152b1800e000413d85b70bde12ac2788b50a55f00e401d85a722a5490e0f39242a4af097c92b47cb852244723b8c7710f954a0e3e4882d90e620b2834c03b007200d40199069252a417a834c0e320d200cc94947cd8c4e4a0c3e6526791a6228a836c8bf106120961f7840a8ec31d844125069807600d4836929b0f9e1d943e2926720d24ab600380010b7a09ea955c3ef0b6a102a954c8bf111920f6455883ca54f00cc93ac3ef24e94a9645f87cca5470b548aa52a188fe454294fc0db253b009c0a2528f8bf24a3a94dc007000617e4157485382ba08c23b4c76910a54a66004800124f316ec20a488f8eca223a834c28720d116ae2d5803b007200cc2d492788fd31da43f452978eca209a94ac3ef0b621022949c5b524d941b615c906ca5230af489147e58f8a23043f2528f912e189a946c2af251710fc944d2710fa916ae01d8039006a00cc2d5926d20bd4a1e313928590624a0e45f8896a5030b3c84f527f8e8a194293ec8c10f8949ee2d4840787de101a93cd15324ef0fbc23d92758b62102a203c47b080d453621f914ca4e704540a252718eda20da937c7c511821f3a936c3ef081116ae2d5905f0b52418a935c8bf0f8549a63e188bf0fed499e14d909c8fcf1f9c932c8b10fa1453623d914ca4c7045c0a245ab8b5616d484e526181fe497e43d925d91561e320b0c16102ca00c292dc16302be00c292cc15902ae00c26a2c6df036e146a3bac0e301f90f861e583e08ee718f43a8854101c6090c2ab887510f61dd43b9886b0f1a22a428280fb08c2193a340c115060d19ee340857d0cf52e065c08d4506c60d5c5ba4d45970235141aa8b9697030d841a9835f1701495e08a8667060d495610e822303f9494e8e9845f23c149460d981b708ad479692891e508c6473a928c46108be475a927c46323e5493612d80250b0e0a12925c21f044a07f2847d20b08c6423a924c25104cd491e12d858506020a12922c073248701dc1185241809e051291fd23f248200d401c904ca48348fc7ee803f1f8d48fe01b803d00863f2291ec24507bd) (ReplayFast.packedGroup 6 0x4c7a9dcc6eb0a3d4ede0d081d2a76b1a4c0aa84daa76721dc9d8c88b0ded4ebe1a68cc6a75b056c1a553758c764dd2689c4a119fa344c31d93ab81ca123c2168650a753038c9d3c3e126fa03ea9d2d38527474dac32753a18c3a1d140d386d108661be49c885048f5f1e943d747ab8f56233a9adc1d526b603ea9cfc15b06994c269848558a5774aec0ea539d8b5e10129cdc74907c14e660db851ca72f18ec24653958ba6109a9c9c3e1101e204c44588a127014e4640588cca71f111428e538d8b424e2e9a99389a522189a9bbc23926ed4e1e0e086eb0a39194e09781d28c9b194c38d864ca70b08dc9c1c75307c14e0637c87210c9d4dfe07e937d8f1e20529bdc75507c14de62188484a6ef4d5496381d4a6eb03942465373a4ba03f29b8c8a10ca14dbe0ea92c70ab14db631d840f091d4dae40b88ae8f3f1e7c40a5369895e140a9b3c0fd01fe03940618d13094234229b2c55926c721f44565361a56203f29afc8410f0d4d7631f82e4a6b749743d353598da2140a996c87910c61362984c6f9260f222c43b52f7a6aa4bbe92f80fca5bf20843d852d78fae1eca96ac14f02f54b46035806d046149869309354a593086444352b781f6193c958c791115d4a86689927981ca03f2933c1210ce20c2291ec0150042051288ec88b0df91e361e9878c906f013c41b48d987e64bda46bc5ad25a923561f3911c91a7094c98348d1885a499a463c2392591231601c92a08aab1d342aa48c187964ac245fc541265922de23092ee91630f4498448ab87964b7a454c3e725a121fe2fe92d690e7150495b486f87d249e2134c25104d10bde12b82f684c7094413143e387960f8a171c3d105c50ac612a82b0855f0954157444387d6110a3bac2410ee910461f48410882f0fa420b427d84a609f213cc25304f109ee129827a84ef094c13b42e587a20b9216fc3d105bd10fe1f5843e85c30f4417042fd84ae0bf217cc25705f120661e5923c87bf0f2c1ef43dd87960f721edc3cb07b510061f3840088270fa4209441587d2105220cc3e9083112ee1f684ba8a0b1504282448d8a8a1232280c5410a011e8640c87a0902f206440b4805903220123f0c8190fc11e4640c8790843321fc10c47a990fe1ea241fc87f107d212643f8848901721fc437478f90fe1e3a3cfc87f0f3d004e40580128f83202c3e0478590161e123bec80b0ef91fae40587ea8ed721cc3b5478390e61e0a42ac87310a9228645588a8908f22ac42347dd91561f7242dc8b710b51fbe45b87ee90c722dc431488b918e2312436c8c710d9216646388589077231c41d4801918e2002442c8d311091dbe469876e90d7234c435485f91a6217a420c8d310811ffe46987fe8fe3234c3f84809914220223fdc8a10ff506be45881ae906b22c441a48079162201a3c0c8b10f011fe646087f88f6b22fc3da475f917e1d7a426c8bf10991cae46a872a91132364395488791ae1caa442c8d10e5515de4438576910722142bb47b5910615da3d9c88b0aed1ec6444857684331ecc10c47ad8f6208623d0c7b504311dbe3d68218835f1e840d740138ede004a3b5c76b00251d9e3b380128ec71d8c009475f8ebe004a2abc2390a7e155c43b88c7118a1b4c37b5357892211621c3c3cd070d0e261e683888a07150428144d98a86136226bc54309ad136e2a184da89171514245448f8a8a123a21ec3eb087911061f5844088770fac21d45518a7e15422a9c53f0aa54cfe2a4933ea677091499d532b87a64caa204c3ef0811051e2a4814689070fbc241440b87de102a988c3d326214c661fa9318a6ab090c96e52ad8eaa4ab2975c5fd25d54b3e1f992cea5670fcc95953538b4209aa3e5c25f0f954aae1e692aaa57b0fcc95e52a387d24a8a203c053080d35162958d44893f153424f45178a92145a202c3ef080911661f9845888a70fcc229445187e61142340c25f0d010d261ea8348869b0f541a6434f87aa0d3a260c3f509810e861e983a087370f4c1cd439987a60e62142c25b05090c0e12f8302860f097c18344c987ea1322261c3f50985109e1f8842689d3152c274434787aa0d1a1a5c3d506950c2e12f830a860b097c182430984be0c2215bc25d056d10961f8842488430fc4210442387e2108a22ac3f308a9115e1f98456898f0fd4263451f8a92147a28dc5490a3514662a485188a3b152428e525187e6494299ec37126794c5e1fa9316a54f097c953506987aa41a293dc05324f54d4602b9274a69f169c33c534d83e605029a5c17b269321e43cec8b70f391ebe3d78218a68f077411853458b0a19e23fac7f510cf21fc43347f3916e1fca9a1c1b503ed4d0616681f6a67f06fc0a3533d87aa1a6c0ad834aa67714fc3aa8554a6730e9c99744c587ea131299bc237074e4cd60d281d2a6671d34998d325047222040e987ab90321eaa997c245263d4cb60d686d9095e140a995c6e107354c3e98791508ab314fc2ac4409809a1022994c3d502b60d1a993c879116b22dc45a53258a7e08e42aa5323a05e3fac0e78fd6898b19c42625321836603340fb44c582421312846d08d20a2132c844531f8a7e1d542aa92af07c1120e0298482873b0f4c1ce531d8436088c0ce47d790161f5a205c05908154c6e98a8247044607ea98cc117098d4c5e2a4854b098117462e885cd0e810bee12b82faa62b)) (q (ReplayFast.packedGroup 6 0x523e368874704724f9c1db93b2a87f090c072943f0ab152360e086eb0a3550ce3a39432a7e708fc04493f2a6fb4df41f1548b834a52263698386a90f0f0498254858a5a1d6431983c10e29520e3aa948098c7090c631548184861562a3fc14f0d121362a3ec7c10f6551ee98386fc9a6f18ec32747a791421e9a699cd330bc234daa3cc16709d148ce34486b2a14b06c40fb48b7a14a22dc90b84632465046e08f811b0461353e0a6814f1a9d51de36892f0a8eb08f41d9874906be0f7aa39c3d3036a08c2a38c1b5073d27ae04489ea8db3491c36c542d82aa50b2a37c057028551b61c483e128d7200440753eda7da1002a0ac3c328294dee122937aa7ab149c9ea54698e360f82a33c1b5262151961a98aeea8c7199c69354618cce19f2a2fc19503260a9aa2ec53104924c0aa2dc24125ca1d4c965880d07c551660d392e6a8af08d43a280c317f14aee11a878f0f524aeaa2ad25f01f5514e4f380faa8a3090ca27d3c501f95116a2281bb06055136030827ca89702240bf5445a54e51141825449825a08cc0e9544784724f9a3e5c3090f9619c428d54458cde146aa21c04b012d51060af8346a87f1234423c84710f550f606c83bf260550ee06c81f6a8730ba49555437915a193aa1ac115060550ce9d98558a86303940718ca2a6131d1c984542f87ea0fcc28c542d8d260cf29b3c021027921169b38844a8571e84425542982aa1a4c964542780fe03f29afd35f01f950963d48802a84718f413888b0a84306540a0541f834e140aa0dc88f11054ffe247848d0b764ffc22053b7856201843b587d4825304a49db53ed8bce4f66447881ca7a31cdc38a46e98dd20ad41cf53af80964b44018538f809a49d2950c79d10220f8a697c6df271d34ae0db852503f934860c981409a3715ec2c5867c96e30acc5b84d13a7da1232684c5a70cf933f609781d099db21b443b4cdb87c20754663c7a91029318e07280fa97f318749f84b7185fe00c2572c1b1036600c24f5c14d02fd1a0e57293d91a564ebc34149e58cca4c4a341c68318c51b661a183068d07344c6848d2b17f227945728ced28361b6434149e7a4ba1eb236cc63d01c60f4495089eb13ce02ec06980cd05aa4adc07d861d0f0e497469792cb10261d6495c871511620f8c69087330d9609c41a88541110a0ccc9df8cc68d0727945728bf9049234ac6898d0919fa33b431e83d1254207fc92a930303fa049466d81b7036234842a086d926a2346c5b880890eea1e2c3c3879d259622140c088b10d064f42a0ec2710699346e69084ed1a36130c25783f92435210e4368842a83734ac31e8d131a1227945fc85250a623484697861d0da2193c452941991161bca9d7c75319d9344e57293d91a5627942508bf9254203649d78d2f1a2633b29d7c52f049203640fe81b3036e1d6431987150db61b7422c93aea82b06d498253f38ab24d240c053af890a349e2d8867c93cb4fcc6978d271a562b941218bf918c6038c67694151a12279405d89e981f6497443d935493cb506495092550c7a0f443a882430a7e4a844f489e526aa230498f88750f1a0d449658cdb25ca22c41bf8271110a1a0c19993aea8334a844f489e50a564d54690878d19b61dce0d686d90ee550563a88243038a116ca0a8558a82f1cb43998714a82b18f443a887b2596497445092e527d21dd43278651013e17e401a85990192189ca09c785113d504615b82d8a7e7349c6958ae518c633b412192a113d227949aa931f0f1a4fcaa07c7590dc21c52a06c43310821232a05c69d0e81502621994078c7e1232335c66b0e81501631f82e2a807179ca00c88f0f714ffe93887b0a7fb010406453fba5964b929fcc60d056d4fde374839e9a271d4c5fc824915ca4a84689852f07c24c0c9f9c3a919b54fae96692e4a7c31b7c291871497f34fac9f093f31a5e1d646958ae517f2342406182352542318c07180fb0f121e94676875327de4fc466d86130dc2156c38a53f58ebe1edc83253f39a562b945fc8d09018608d43a2861d18c64fc6071863d256d4fbe0d283a703a94e6e1da939aa7db4d7c07d53eb95ca2fe49f08d091a4e34ac061823526aa21ec92e80fb01c6318a9f4c0e301f54f869f08bf8a7cf1d1c2ac53e195ca4f846768d2b046a4a843a98d1327060e9c1da8cdb1a5e18cc37087590a5a1c529f0cae51a4e33b495089e913ca34ac9f083a727ce336a9ddc3b527754f9e63193e58f1a4d529f1c2a925c94f865728d27046a4c7a429c54b10a54f7e3a493dd87c21be49edc88b101d4e4e09d813900614d9e43184daa5432b949b383c52542342469583a31a5e1d1430e8ced04824e4a9e9c055054d4a869e98d2b074633b4572875304824a829ecc24119d94f5e04480fca5434e0c689c81311422054424878f0942344c95053d58dbe06dc9c75365a6ca193a9e9cd2707462b94121931f19d94f461388351069a4bd29b3cd2b26ce2b929e7c63d27494d9e5fc8235074633b49c288150f1e1ea49b38d0901864aea9b3c3a317f233b49c2881311422054424878f0ea64f3c69382351a264d9a9e7cd2b17f21d4411c83a319da4e1440a887d0ab14f360299274a74b1d4c9d253cb8f3a1e2a9e4c20d274d4f1e3e08822a78b497c2ac53c3a5961e1a9e0c22b0339141636c84330a094efe92d834ca77b03ac24753bb846e) (q (ReplayFast.packedGroup 6 0x3e5c74485e90c3a0a341688f4f1eca0c3c1bc83b90562002c007808f06b20bda2f4d4e72a023c742fc822d07aa1cec2f285e90c4216dc35486ef050a0174047816b0ab613dc29a850709d1219e1e494fd1daa389c777886f10ce3b7a437c03b0b7610b403183e904ae11742fb84011036208c40e87610f6a1df4a7d48678076389c2dd842d00c60fa412b83c92a023b342fc886f11261ec42f285e70caa197c32e86590e96191c771888710ce540c200881b10461d843be841728fe023aa81c3d508c63b9c73794e38a0e02b426384570042160c142486faa023b342fc803b0b7610b403183e904ae20b43bd886f082e023c24384d502d6538c77385070ab63b8c27b865f0d521ed444694c69a2700ec21687bf104222a4231845d1a2553f62dd842d00c60fa412b94e70e6e1cfc11783c9044e00e4a818e2f1f1a4924a7e87b71e321d84a808417093e3df426a85f70f6a129c32a865f0ab63e0428e84c0aa07541c21695031151541e01c876caa0b1f0492455038072540c231845d2492344e2dd842d00c61edc3df87b90ec21dec447886f011e02342f2823b01ca191c6895503807216ec21680632a061d8420b84d524921efc3dc877b111e023c2f3816b0d5213dc2ad8fbeaa0700e42dd842d00c60f543bb87b7111a023c13485e702d60d8c35483751ebd54061e994ff8c1e02dc15b54fd8b76018c12b85f924921edc3df87b90ec21ed43bd94fb911e21bc20b865f0cba196404785e50bce18eca3f874b10ce221aa7cc5b10809506ea0d85e6a9ef17e43da54f585220242a79c5fd087d53c601c80371d4153be2c18454a8071674a018268a9db1d54460529fa53e4922a75c54501d60862a74c76b0f7d539e1ea94e58ba601ec14254e387aa11442298583003e0a12a70c6032565537e04b94dd803e036aa6dc0a129b31efca68c783019152be2488628a86b16ec20853ef8a0e4aca9a0c071084d3c3605285fd08813c2605080c89e0f156c27a4f038032009c06d44838b62120a780c071012d3be633286769def16a42024ef587a60f54779c1210ce20c2a764c6030c693a9602688249c7f3c0c06240058006001415887e705f91f36451865081231f340488ec9053238fc01a94d88f9b1f3475293ef1df23bcc0488ec9045a0f4c110822705320a5c71f819d1dee05d45b18b61074e4d0459c4ef387a60f5418a94b11de939ce1d38cdc8f9b0f4c0488ec9295e534478694db0f9a07147838ef3058239cc064809901423c02783c1c51df639cc0f88f069df7027c06447cd81223b2402a85b307aa0f4ca1a8ef502821f341b98ef7032638fc3618f0924da0b2c15c8efb1df23bcc2178379061a33323e6c0911d9201540a2802729a23c34a6d85b307aa0f4ca1a8ef50cf619f42c582b71de63c342fc86ef01223b241668e7305360b2c7848ef90b321f34a6a54db81223b2422d93511df6118ca6c54d181220b3c76454af81223b24a5793ef0efe4a940488ec929a253661668e72a9a33be41ea83d3286a3bd4a6a94d11de5535e377867ea9ab0de4a69c5f925f1534604882b91d914fbe04882cb1d913c0e3c087ba9e033c0430782b6812352cc77a8091062e3a941878ef702e70f540ca945e812305cc150817329663bd41ea8f090b3a3c0c77d804704d21efc3cb877b104202442178e3f0336517a048c3d307aa100466f8cbd199a0bbc1a883d50d8a1a0c1ba874f0d1605ac0cd81950d6638fc75288bb012204dc3d4824101864fbaa67c1f124815336387867aa9971994387867ea9932fa45f383a917f552b62f08682a9571aa41ba4f0382e60f54781945f8d8a0dd2781cf0902e605ac1b984091c7e00e413487bf0f2e16c433d867d24da199402b80531e063a947398107026e073c77c87131e0d3bfe21685bb00c6105a0b9c26102e63bfc77d945f08120a9aa2fc5a9045a0884a554eff82e608b411085a3008e41943dc888f28be3a940ce809309963c1c7818665295a1aa427884ef0d86130478494c71dfe109c2bc867f0a4e12aaa63c4290b764beaa56d45f1d4a011c2d190650f7e1e5c0b9816b295a132c78186651e0e04dc77b94b31dea1a0c974867d1df2169c0e78f091ce60f4c1ea82bd1de60de4699835b1995517e0b9826128be531636194c38b4e19f4a5bc5850bdd38a626e931296bf172421341739dee0f5497a86c302e5279e08b814282e73bdca5b94b31dea098478482a70b3a09a43db87bf0f721f8c3cb888f297a05cc75244098b6210220b9d4ad00fe0f5497a86a91c520f4c1e4817316c62d7c5b08b4b151604dc19680e3048203f40d289e682e70f4c1e483d502de05cca6183591972313c17d8ad10ade1b5c32c80e301fa178c3c3863d0ea62212a61c3d30792314c6658ad501c603f43c392cb0ede0e0416f54c187aa52fe65e8b6506b2337aa5ec04b2977050ca5cc021012d52de0198047252a3beaa5ac477080952ce1e983d52963199c18254af859e3c32a56c3d307aa040408283031de952ae93694a900ae0672a54c5a90811529e3329318a65b132c996933aa94b18f432754a3876622aaa50c3cd0da62212a4fc21f044a50eaa4ed49d19be0ea4666549d875a0ecc6ae549b8ea64e9e12093a6a933205c444466b8cde19aa37cc6d30df1525e2ad84a2a92b010c1315493818608d40ea54918d121abaa03c0eb280d) (ReplayFast.packedGroup 6 0x539c1e486132a2a09a43db87bf0f721d843bd8821111e3e6c7998f791c5e54eca9c8ef50b76105c20a886f0ebe02342f285e71f02054c31d8489047604343a58219286d538e08582eb08ee3cf4948d50b01213e5e048950b0216543c0484867885e100223dd2910c45042e08582eb0122539c23b8f9701220a3c23d82eb021611dc72f447b9caa11eca9e859d24921ee444787bf0ef61edc3b085bb085a018c43785e7082e05ac35484d509f1042eaa3847b1caa54f42ce82510122539c1e4886700fe49243db87bf0f721d843bd8821111e3e6c7178f791d0a54eca9c83e90b7621bca938417011a179c11d814f0ebe03cc085810f0f4221a4a3f486788f63954a9e859d249211ec72a953d0b3a0bac22d809129ce1efc41094e310ce0242aa3d54705d611fc7c2554788f63954a9e859d24923954a9e859d05d6116c04894e70f7e2084a71d4e3080155169e3826888f702441478e55007200fc02382eb1ca211ec719553d81220a3ca7a953d1f865514a7a8e5504c20bac23c9522aa8b53d4a9e8fc31caa398c01c924929ea0bac3df88211f3611e47c44f9b9caa00e4175845b1f3554f6a7a8e551cc600e4175845b0b4254f43df88211f7611dc7c48f9b9f361002a9ece552a5f168401c9248aa3b17e42fb8f272a023ea272ac091051e547472a953d1c7600d4737551daa7a547472a82eb2a5e11ec76a4e5581220a1c72a55439cee540474655418b76179272ace551daa0bac23b8ee6aa7f01bc449553d850e0242a9dce5100c63de2a9cce51085a3de2a9bd4d52a6b1f543c18efa9cab53d40488e55050e3baa72ac59b05d6116c04894e7051e3954200881d111e208c3be83d5050e0a3476d8e3b1da2018c2dd94c710de54941b28d3a9f3753d404894e7085e10ac7cd54f1808653c471b55338cca4c2aa98c3791e310bae048829105d554be023803b1c7554b636185eeaa5704140838ecf1dea3b8aa94c1f101b5549e04f80a11e3254047be42eb81220a1c17552d78bfa4b5c97555258076208c40e877d111e023c1ae92fa9cab10a42178e5485d753e41759523aa4616742cd8ed4aa473e242d18eea85d753e41758090aa43160c31a551f885e4beaa8ec28f0121546e087875ea98316b4a8d532d8e1e18d2449c04b0326025a363c14f246610d6363817a87ff52943ec88b0865f16b43878676865b141c26042eb85d65454a7383d52a1610d476a8eeb1db63b3c21488930d5253040b5951d1da213c42778cdf197a33c467a8cf9065a0cbc1ff932d11a23a840c98e3aaa3b1b1444954c185d610d444986c505d610d4a8a8ed529ce3b6c775842929823b42a7dc487094d224ea8a85ad29ce3b6c76a8eeb0852542c76783d307aa19f433d85850b161c441428ed3003e53ec15b8ecc90df018c047443585d65454a8f8893086a21bc215951d2a420afc7935521a9f60b4c7b9551d8856018c02383d52a3a419438787bf0f721dec447808f298e05ac354837525ea3d5a437c893008e5454a738f9b085e41943df8821080221bc78e94e729f60b4c7b254fb87a60de4666486f85925404744845f1f2110d6a7394fb086a21baa7dc28f1cc510d6a8f842929f6011c1f385ad04a21cdc11383d520ca1edc3df87b90ec220844478401298e1aa433d867d0e1e161432a858b0cca0a143da851b00ba007c037841508ae10d472b551fa9ce3de47c488670b760f5401c842d00c641943df87b90ef6223c04785e702d61aa497a83751e9554762dd85ad085a41943dc888f0bce1aa4a8dc6352a33162c33c5515aa16545476a8f3306260c5c1878f611d663d2c2d687112a3152ae0b594aaaa2b5454a858ecf2a363b440b98ea1062a0b4c769551b87a60c441868ea11da61c441e381f31dcd54564498313062e0c3c1699514aa330f5433f867b0b0a0a141b99517802a00840a155159e8e05cc75754fd8e2219fa449d50b29ce53f47a0804724921ee444794c70d5219ec3878f3c85d70baca888892aa27018c0ba808eaa23539ca7e95032a163b3c7a180472492344ca87c28f1c8d54366899248aa170f4c1ea9509860a0c0c2c2950780420a12a81c3d307aa52c479954fd87a60f54a588f36a9c710a4217886e91270f4c1ea94b11e811db62658ec085d7539c1758f891f363bac7e18047051e398c21588931d32118c3b688a89127539c7cd842b008e224c7d4845d1152208c3e0828d20ca0c3c7ad4e5b81560ada449d4e71f3610ac031804707aa396c92480150f6e0a143b088929cb702b4a738f9b0856018c023828d24923d6c3df877b011e05d406d8ec103e23eea449c5830b6e4af424384148c43027c06243b98ab612aa175c3b90c420bac433c28f1ca10bae175828f1ccd0bae17594e32a02224c2fc886691270baca7188930caa197c72d54e3851e395a72dc04729ce0f541478e551cb610a492487bf104210042318e5f29c638ca449c04707ce53ec12b94fc85d7011c1f394fb04ae11742fb889305d653f6a8287b2a9f7539c1ea85b70b760a140378e549127117402394e720ca1efc4108401085221be1478e5485d70f4c1ea82ed05d634d2433c28f1c8518861dc828f1c750ee6a7388671ef23b6c7cf8047085e0ee47c8845d0bd31db420043b9885e011ca7395011e3a17e492487b70f7e1ef43dd87b9254a1f8c3bd88211012226c44788a908c6)))) (q (q (ReplayFast.packedGroup 6 0x15362a3854d0951559608a92f2a62f199498b5563822e130aab0c60308a14f26038842299b7030c11a8745076a4f2466d555f8dd607041cf53dd8e921b449ee555d8cba1b4c17e539580f64e522aac53f0aaa4c9c359555b86da0d322f2d3d90bc9556608d930aaaaf01a413d465b8cb6197c1c355558b921092853c783214d554e1df8308aaa31b7c28b554f8b3a4922aa6c60308a9552e3078456aa8f121ca2e554381421184062553b8332062c118550f8a6a06dc29e550b836e147aa80c4fb0d3213d21c5c38b0611517605085f728b9538e2dd842d00c61052a6bc5bd289951e62dd842d0bcd5176230843ea8a3118c200532d8d4a51e2967c57b0af212442129287803e11527b2c0a10bee1184943843e9cd70f0ca2e47e9807e00e47e84005800a15ac13287b7254a1f8c735400585f200143f487bd04c53a460218379020a0ac43e992a50fd21edc17e856b20c9181673c8605061e3d92302c6051d023a4474a4e9da0ca09f493e87b89d230f4c0f9816e8c0b05cc02385a320ca1edc95287e3259e39dca80954320da49ac0488737044e39f4195945105f615c42b786550cbe09f4748800b263213f428e844108b6117474e85ad0c0a4cb2a28c25d0122003c006810f04fa3a442b685b70b7a0fd433293191d3213f42d384410b2a11743028e9ca59f02441bc8e6b06563d960b98e7c9d13199428393189cd70be417b8571001e0ac272dc5a3008e41923f2c8bd0d65042e0858e5b1cd509e674487b720ca15ac2b382fb0fca09e2744d26b0fc6538a735c2d11d09396e085950f2966024402385a305a239e47358317020a396c73b8f651cfa0cac83287b724d61f8c17d856f0caa197c13e8e9100ba01a474483d309ba109c9858583004e0ada7b2cf171d293c8622e8e9c9cb7041418b85a3008e132c7488e950cca396c73e8f178d8a4ba272dc091065641943db926b0fc641b417d82f70ae215bc13c827d055601740348e8909ba108c260848709fa141c2218e8c9c5b08dc66d4e2b86563d7a0e6c5a3008e49220b7c713078d042ea8794b302163d84740816f057a3c5a0b7ceaf09963dac3328f6d1c563dd402385a31e620c5c83287bb11361edc3b085f9039a1bbc0b741cd812209d43138f6708b60fe428392cf0982124426a92a31ec905be2fc84cb1ed6199402385a3062e41943dd889b0f7a1fec3db906d254a1f041f38e2d0122094c1e483d50cfe19ec2bd85a70d521b140e68f731e8e3d9c2de832b014a21fc975845d04ea1ecc65d836705ba0e041c1843f0e92196411e816f29d6221a715ceaf09963daca658f6c9c4b1c3c178c5ad0cfd07362658f6b27de3db2085d50f29660884113810b1d0a39e473581f7008e168c18990650f6e1efc3e08797039909d622e85f70c4d073608283e70122543419583391cfa38940e6837904ea39da0e6c3d3199604bc0e68b6084eb024412983d305e20e9c629827504e61ecc3af85f101320ada712c10507aa04dc0b5945e8217543ca59810b1d6652cc799810500860c4c717809104a60f4c1e483d5057a3c641bc89bd18a2332c65c82db066e09cca4a87b70ebe2b4c051950a87b30cac1b3410b82160bac79e410b8b46011c04883d30442089c1ea83131c4a38ac08284cb02160cac6278cb91976543483283a707520f640fd87bf19921e5c298813715a2330c0ba80e328a1042e08585a3008e551c72d90650f76226ca6b410b82163c8479194cb8b5a532a72dcf5f1f6e3cac33286c52a76396aa6bc5f708ba535aaa3d5472a02396c7a9857b0b165526362867caa8f3c847898f231e3e19949f786c52a7715ec33e54d78c4e1bbc15e8f131d4f1b1433d4e2b8b46011c75395010216396c75c8ec50be215ec2c5845d20ca1eec44d94d70c4d389618985a3008e02441e983c907aa0de48328c51199632e43db87bf05b60cdc95287971c56389416a8ad31d8a09042fc82b10146514a715c37907a60f5465c809118a20ce419b832b05b609cc66583e704a60f24082875f014654ec715950b15a554ee1e98ccb039a2d840978be701b2333c1fc8ccc839b05ac1b981370d060734a8a48bd902e22f2a87d4b307aa3b54737950f1da254ec750804509963b8c77386650d8a0dd433e867b0336165c2bd85a70b5a1bbc71d8e5b27de3bac7778ecd1dbe10bc2fc845d11a954f635485e6aa7752cca8781731da154e60248f00a7df11cc9f7551985fa1fac3d955158e9e1acc45e881707c554463a783e2aa1f39bc76782d11da60c34048832b07a60f5465c8379057a3b3269cc57b2a3134c61e983d51a6234e41da8bfcaa1b0f4c1ea8cb919760e9c5f2550b8482514aa7ac7711045538e13c856f05f55386935827aa9bf16142be85eea9730124a6f543788b6036a948c5a50bdd3e6e1ea92569cb70f4c72d4f9788fe12aa7bcc61d256d3cde0488271054d39560388892891309c403f82a688eb0064a5c42eb88fe0ee20a9c47529c1042e1e986051cb50246048950b02a6538c0858e552a7a167413082eb012239e4240951082a7538c7cb810b1caa54f42ce82eb0122539c0a984892a0211b49488f371e863ccc7888d1304cd122608580912a163ce20a9d4e31caa3e5c01c810b2a7a167404894e702a64a4479b8f432a1a3cca0a9c0a107d6538c72a8f97007201fc085953d0b3a098412894f50122) (ReplayFast.packedGroup 6 0x5a0e0a786892cd30d8cb3456238d16588ab40c3b128b1563e3a3958eacff212440a56138b96584ab3ec40f0ab2211c9de54cf822a533ab3dc23707620f7ab06c3612c1959e645e961eacef16142c586448fcb08f43a794a307661f94b3ac80f0e3e222c97e5633825e08f41da88ab102220543ce87a92c6559ce0a6868b086959c61af86828fcb0d943f29474a7b3095c9ec52e7834a0eac973558f847e04ccac7566f84b6097c1a45327a64e1ad2b36c2330ab221e443b879d0f4a58ceb19817aacd7528436983af11861bdaae4c55b21d14d2632195c8a4074d240bc5093a406424c8fc55af847a56bab34c1330869599e29c8484ab5f04b41d895aea2b3013c09f4719a2b210ac8a946b98cca19f235ac6b90e321ad2b32c1b7098d598e0db81f8acc303c4118565f84722aaab2ec13509a1596e28f822309d15966099812f17a1595e075877982aa1de23d5c6f70f56074ab23c8b51116591a3bcc40f0d261de2b2ac3f908cd594e0a78178aad704bc0c053998a564e62359d56b019110d621a86b2aca304b4963564f8e9a1562b26c027004203c29a5d34b0aa5592e0b3834ea58f0edc96344d982aa1362b24c12f02662fdab23c6f50e3e1aca325c64b2c121ae2422c12d02f51de6422848e8ec71de43b1530b8a3a145c0dd930a8feb12bc3fa56458f3e5762b21c7510aa159061fc812f220158fe109848ea29710bc216914aaa3316ac0b451e5847a04b41d8951902f9447688e880ea1034794843907f08ba4202b06c3b12c1958f62e18418ac7707040dc84c6ac0b11bcb02563982ce0d32a70d4e10f6d48b6858909f0852428a825d04b244a10ac916562787861c522f4c0470bd1555e2e19556a14f0474b13501590da203a102c03f214e18820ecc03f214e031a0ebcfef062e40520c0c1d7040607620bec181040a05f2b1bc1a5026a4ccab1ac1a5266558ce10581d2a58f511c96381d88aaf1d1c2ab563195d20d5c56a562f972a0d8c6d9562d80da13a2ac9c74d2b2558ae0e083a08197032c8b047658d161d944f541af835e1d9ab14c07909ca109ab13c38d0611589611f868b0aab1d342aa5623916a1acab10c133064d587e3a186b2ac3b1a2c0a692c8ac371d34b0cc23f0ab1585e3bd87d4ac2b1174454526fa4de09ea416c7c9105a4a8ab09c49700f61092b03c0172c0d584601b8ff4ac1f103c26d5215885a10bc90a560da6764abc40c560b8ab612a2ac9d5930ab1456e36284fa8197454422e915a818f032c00180c6811b00ec046555580e25552046c08d25a74b4c4545609916a229a845d08b08ba4222849c45f2125581e00f8096ac0b124c95e560380e210922f2c5e50801580645986b2aab306c4091483784b620da94fc039253d4f661f693d8a62f4c5caac4e91862a3a4296bc3eb25ad236630388d891ab167c46a55df8482577a302d4b30c0957fe3a185549a27167c68943ff8c7a0ffa36cc0770db127ae11d89eaa75309049d44557875a155a4f4c24313d156fe02195be84eb167c13a54eb87a253aaa04c0eb281114160d68504a7d309049f455e184864c7aaadc5a32bfd058e0b195e0a9e3056caad47e9808e1fa2a45c3af291552163709484a7370984a784d45846e4e6a695c2491a5534be2938d2e90ff095443f48198eaa20622a4c5491a8957fe0238400ab4f166cad355fd813e17e415755fb8a0e115aafcc5ab028957de0258193028557d62e285c70e810f6618783d8abe71a2c19e55f18ab2211c247547b8ea21874a3d9446abdf11fc013801903da036a28dc1b70a3557b603c8422abd7088c10e81f8abd3181c22c55e78a52131aaf2c5cb0849578e03a8230abc309fc1a655df87b6577696688b0800b02447ad8f271e820de41958004a53f4a7c04546058c0a3a12aedc66b0611576611e817a8feb0554349835305d213643fa942c928b096c1f885d32581250e4a189450b29575e11b8241047a2a1a8ffd1f508ba47faaeac133168d574eae98135025e2d8aae9cb3d02662fa2888c4af222157461d283a717e9573e1d283a717e157361748320ab97183c05b85330a56115a9d5c63b01ca2054409878f109222849d580fcab9319042ca49e981c627a2ae3c0e50c76123aae2c0b50a1e115aae1c63b2add33b645f8ced0aa516d611c81d4881716d420555c18cce19e2adfc31d20c949de0299276ab7b16ccaa45513806e544aaddc0392a9d56e694f808eab6f0454adac04f028553f62d694fcab6711e49a8526184864982a7bc2550b3253daad8c35f2b5f05eca8cc79f07bd4f66087865f2a314bee9ec92faab5b16b4388957cab57045409e55a9a0da5172ad3c42f115156960e29580aa4b10bca9255a38b3a5412712c6671c495636ac68400ab2f16d402c9596a85750ac24655a1909212329b1d3630c9d567e01f9248ab3b1674135559b8cce566608a8308882b01a42e18414ab2f11dc41255958ece20d4a2e5593a64e1adaac8c0550285563e9a58558ab1b208c3c280c8ab1716c402b926c8993162c2645589816e183c22c558788d24d42ac2c6670611560e3898538ab031bbc29c557f822a050aaa9c667022a554aabec6670cfd50160759404aaf70f140fe5579847255deab68558aaeb0f1438a55738ea618ec1209571aace0f8aab7c75126aa55b69b18650aad71e043b355698ea60f72ab3d3711025)) (q (ReplayFast.packedGroup 6 0x22eb9f83e1047a022abbdc02104fe0c0abbcc5f7088154962de806110365494935944cad9318ecabc554b81d65b22922c6730cea4d228c7c3d50d361d028a5c0b72a953ff603d8ffca00b49141424ff7a31e464c21690048e333fdc8a587189ffb174c2124ff79ffa3fd42148ff6aeef19ac18246698cda19a43a0542585d25092bbac6630cc21d022d4c5a929695dce120975eaee316cc33f576f8dc20e82379c6d10de54ece3a386d3276615429aec0eb26b95db640a887d29015dae3d2880f07b51a5634b86950b295da63a9877525624ad2bb3c3e3042620443ce944aa54309041ac92a113d55d9631e88b0add718acb75537d84824df2bb1c371273d5d86aa187c328b94df69be80fcaebf1a24a8a544b8476512a3cfc79f2e115d763a5948110f221ec45a88a10d5e5d6e3928650aeb30d9495657578052115abaac1f90176042aba9c4bf0a3d47961af91e4aea316a4936574f88425ad4ba6c5cf0e815d2eafa85eeae775274b9d57498c7618f464a48c1851a2302ba3c2412e395a162f096852e155d1631e970aae8713c406c852f04925cf43ac8e6b078a18cc38a81fd0dba1b6c0d982b70cfa5d0613782d8ae7f09041f056098bc218f4b049490ae7b13c433d573b9b1a0e946b6573984821d4c9d583e08fb318f417287d92e171d2cb8556c98c7e501cb6482e4ac7f18ec3a585e10ca2229c45688632c7d5cde9be80faae4f1784b93573582b606723cac04320ca1e5409b573385460a840ce563f909258fab98c66509815cbe31d971cae5b0394a4d5727ae4e1942b04d6090ca13a761af83591d3955b63058450a8db1d2cab648c1851e0672400c28d069d1f6e3a788c084071d4c31e820305c6081c106946c84071f6c9658801101a0e241019382ae575014a0396c990921f7a9d1c75327460f72a74c25100c253a413144b587da10fc41c9271002612d43d855798ea255e28d8c107020a46c22e2c5c52a5916be2d784790c69480e1f8920298970ea46254c4d989a5b22b94c7510e8e36d2b93d6090d5d1b6608c86d88b9b18242e651638b46458ab7ac23b2de95aee3a596baa77b18fc9de4269807209a2b92c5a12b3d4e6636f9398ac731a94b1c56058c0e5812a33c3c328cd50ae2a2942aac5b01c4b1655e5892e5792901c5cb0b2929de11f920294df29bc2578a76ae47181c22857218b8a1912b21c17f0f3e0f6a9b1c75126c6590a9b5d36b2e1117362e68644a69708e4097934aae3f172c24b8644ae3b4dac9c14fd99f9a10bc83f4fd39fa610a47ec536ba6d635f2a79c0a529e54cfe99f954ca78f396c9e3955aa2c7167c2cd9162a44b16742d085a324495c6e27d84f302ba13a2b8ac3a72e2955de3a89576adcf19c4b73571980863f92b8bc5a120c95516819920d229247e401d95452b4d559e3a9956727095c560d28e2cae2706740ae84f2ae2304bc5d7567386ba59cab87c23d06ca5c22b86c11b098555b696e85e12ad95c2e2f08650ae131d4c1f145e98b4617a2850c42b21414d963a8936499fb08cc67e5459a6d64e0a6bec7530c9d313662683a9076a302a626cd77074e311a607cc4d07520ed46074c4d989a0e9c6be511d87664474b3d542587564aaca129458ae0f0f1495c56cdadf22c2aaf9c6070926114239ec73f0e7a182415b96cd015e08c29b7d5f304160e1a80ac24326dd141680a8504ae0b5c14a3a5307a60e4bf2ad0d5a110294dbe061936eae0b22f435a570396160edc56a5701a4ce4cb2b7fc06904f95bf6044817caddb0eccb7656f9adf22aac1d78af0adf7187437c4c1d87560eb460e4aa987620e9455451c3a37e472c22e91c2adf30ea41da8aa8adef59dcb55867cadeb08f41198aaaade717fc31a56f1a1be467418b9130addf09142ac56ed875a358ab75c62f0b295ba609984d0adab5b545c556e78242131ab71d6e32dcb5b94584836315215b961af836115415b8e3418ad506ca2a2ab18c36106b6313a636c35318d95196a32963116115196a32836106b62b42a32d4650d055b86b4984e8ac7b01a4b1e56df8092025ab6ed6dd07660ed455356dd956e0ec457356db883a01f2b6ccc830c3a3242b6bc01b0052036aa6ec01529b95b561b18cdeacb71cd439c965aada70eac6b256d187563572abac7350e5e14c4aba56cf856602e2b66c0b32d6d5b2e0a68a04ad93305c6b083af1b615b1e08b813e8c9717843a5864aad8b0ea460356c388be4412984c61d26115b066728ccb117e339ab5fc667060d5af6b4f8ceb1ac60eac60c56bb8e9a1d3c6d655d5826a5752b5ccd891bc60d945d256b78c120adab17d62f19d55ad62e58420ad5715e4b5556b39b6a30641d78d62ad632cf41db8b989a93053c0a68d4898230e941d883b3182156be0a795aead5f0d941b08b649a970d846a556ad8e9e1d4c6f156ab8af61912b54c59f01195a9e1d883b318992ff61d883a517f95a961d883a5181d5a8e5e883b518c95a861d883a517a55a7eb4e8bf7074e3362b4ec3b1074a30325f1c3b107662f8ab47c73f0e6a1cf4397968ead37181c22a56998bc2411c914d22908564882b4bc0a9014e08c2b4ac015002e03c2b49c075084958fe344840f2c7e136ab48c6650a2d5a3e2e88284a58f08e4963568d968604d45b6568b804e04fab44c25d04be28b4b158a08ac670d94b19568782920d3ab42d6090d69) (q (ReplayFast.packedGroup 6 0x39cab31c2472cc55f0e360875caf831d042899518af7f0efc9a157bd869a173c3529340ad9f06f4b6757bb9f86118c74c46f987521be2bb6c46308be3eb2b59c0b508b14b3e23492ceacc3117c7d245ff8bfe18043a05649ad2e59826bdc5ad1f1118c6318862d0b29312eb248b45026a2dba606d6b3189630341da8d7a98970e9c6254b7f96fe5db41ac835519d5489633284c6a2c748948b191550b32454abc1c6730cea1652bbacb99075a2e12bb6cb6f06a62e526b3c3b71acd2dfe6628b7f06be350abb1c7132ee144b6860831522595d6e02284008bcb166c2de85e4ae671994bca5701819a1a72b7dc70f2f41507e36a941e908f211c9aa56c190d65b02b27c2432c9d592e352964aa5f710bc97d95a6aadb141cb735535aa6a534a25cc06307da1d843af84b91dfd54c62e9828d20d20a12a94c45b0955549e2488ffca92b116c2319495077246caa8cc669098d540e058849508a553a6286956ca9a3143c0ef8536a59f4b3c2488825002a005ca778424a993124421254998b6219faa4ac45b29f1502e34d9762a7e308d406193f0a8070e9c9c2538b86b24daa9afd70120d14d1e2bd858b0cfd4b6e313978d113d3e360e78c05a992304460e8c049f13199433f4f85815a036a7c0c04f015a54a27bec54d2ee9152e2a5940a9ef31d147bc42078b56050c0a28187268d03fe025978281f303e410380fe8d6f1d2c4088813116a2284bad86b690b31564269885910ed38b63a481a71c593d86072935f2b8d3d2e3a296fa9e6715e42c2867e8fe30eb43f84f19836e14ac95c82d503f93b5631e956e9d6714242604e85adce4cb2737ca23144200c249fc93f127a00c2728ce512ce22ed2728c36106ca2d9a717c60308ad27865c68d3d06aa33823bcc63b0ef117b62f585ed0b2918163028e6e937b546411849b784ba096416c49018b1216042f746d78b4616748ea45fb8b0615ec2f745c186c20ecc190437b8d360d2a17acae503ed08b62ad88b682131244045c46b292d00367998ed50122094c71783d307920f54a81800d01163d841898c511972332c4de832b06720cdc1398f4b05420a7ca918e5115a6336413280390482038cb84863d28b61d4c3db8815101a086444285fb2ef9022e0068f331daa0aec16882d31e323a147c68011a9a64a943db9724801b540c7998ed507a60044742803f001a0c5c1898eb31ec2022c1e387131f09022e0f98f8480230af41689530801b540c7998ed507a600341bc8f1929fe0afc15e8f7d1f1a3a142fb84610b424d4ca93938b0f7e0ebca68400d80220f541e480911c5e3ccc76a9503001a3d2c1298f6105760b441698f191d0a3e341c1952726a64b6c3db87bf05ba1dec084833904e61d7c4e282a1053e3e2472889e10c92526404541099e663b541688e852a4e02441ea89b72ed900461ea83c9012238bc7998ed52a0600347a5822d04a6004417782f5189e04247b082bb05a20b4c78c8e851f1a0ab42d093530f6e1ed42de82a11f110426a81810f1f020f541778cbb07a60de41d4950d1e323324a7f9399294d00361958263189e32ec3db926b0fc62b44662824101c618f43a986d705f600340d4810904fa08643d085c1102a22241bd973e8daf038c120856f0dae196413e872b110a22240338900845b540c7998ed50122094c71783c907aa3acc08581052a4e08b47a5832b292a313c65d89b70f6e1d7c3f1806700ca2b4466282fb048218f43a986d70cb222143958889120320343ee87a12e7e0df4171422d92021b14a818eb3020a3ccc0858ed5045a08841ea83752e66548c3ca81cf1ec24ba47c249019e66042ca9395031d66041476a809107aa05ac1ba82a1053e1aa47c48e510b7a53a4a01808912015db6a74829f1ca13ccea598f3301220a5c7a5832b07a60f54165976d1ec20c3465c576d85960ae4a98d5311ec1595e01e81cf0191209e2d5804b2bf2050c0ef8826ac8f08f41208a9ca9c31d34bb654798c7e595aa00c5f90c4d4a4ea098efaa4df095404f875e9157016494944718e920d8445588112c8e203a029c47100a6036a459c8b30ad2159c93782ae9167492445987b70ada4a94157536f8b3a56eca0094789167538492447f186ae0ba434586d30fe222ccb0f47f18fe21ffc9b752afa6aa4abcb8457b9836e092429281faaf3f02240bc486da8ce06d498195b703f521864368860837f06fcbcf578780925e1abdbd68b2f2a1472bdac12d17455eceb458595089e1472bd8c543094230b2bd7c6630cca146abd4c1c127721314bd457ad878e4ee4a4684450a795eae0e097a98dd60e72bd3c8cf2f4b205c1f057a39f72132c7c757a18b5a18d2bcac3f30b5a5e52bcfc1bb00611d961ae876487bf331c1ef5757aeae1652bcec61d27bd5e6e11584e8af33089428f57978b9213a29dcc1c127715a2e37186e70b291a7600b968a8b8f171c34e8594abf7137428395fb0b16130221ec5450a8210f2bcac6030b295e4e020978510621002bc8c4dd1f255e3e2a28541014a17f4221528585323b5a30fc5f708764a1430f578d8f825c92bc5c5410a7e14a42978dd6af1317e49c4443d90521d8441a881b087a000c20057858a8a1504bc25787815a00c221dc5450a8217dc21d54358a8a150ca1a5785814210f2bc1c11700615e063b08efeaeff018c209577da54a028c15881a90ebd) (ReplayFast.packedGroup 6 0x90c98f83a30eaa15641fa88e714925f942a4896691cf243c12188e707ca33b450689970f1a293a4b3d33912cd255e99684f491fb18f4c0643fd81ca513a0bbd80112ae0ff41a88591005e05dc184837a82ef23f40bb895707fa26244df49d98eea4f0c45849bf82920fc41fa932d07fa0d44c008591005e0c24739827103a208f41af8903137e275407187750a861e1c92e92cb0ede204c16f82e506fa51a23fcc7f90f7123f64c0835f03a105de0bb88fd0112265a0bbc177011207441af890292b310bc8ca417792b209c40b8817707e20fd44ab932d07fa2624506890f148e150c4ec8a4e93f706b40d28a4912ce5f6c27a49d981c618f417287df10fa08649aa81ad034a292c52497db12cd25662c883fd005e60041a88957061239ca4abc1d107fa26241ac89f52fde241c4c2980b0eea08f4c00878724ba21eca418a0309d627f42a1814f0ede06b40d289ff2fb625621fec1d106b2255c483898507fa280c3aa97ef2902274e92f877487fb07441ac8957300213ac4fe97ef07ea0fcc9dc89ff004a161c142816b07de00741f889fb012e12bc800903d206a01a42e1842907fa0fec74e904505363fe24abc1d106be240c4e98a2303a20d7c1a88981302660041e5823d07ea0fcc9dc83f1265a29a431f89d5029e603c4ec816b3022069c4ab9815280a1f7c965887d101a5204b9f89dd074609244fc853110d96056154941513f1604631f823d07961dbc3d6880d0fba5cfc17183a305524c144fc580f833e088c3d698090fba603613882e493a7288c0e8835f06a20fd41f993b907e24cb4534823d079626044ea89d3029e603c0cf876f0f0e6032c07d801302208acc048271301d604e3a989e2b01f604cc0787deb0270b9431e89e2b0230fc41f9849f13c618dc39a8753301e1f7c40a82e32e7e0aa41d1839eb01f1e3cc06c77501122732511c1d106be288ac05c98501c6241ac04c69b0699243601d890cb00f02247f54925805e007409f8924b00b1b3c3668882a4a718ecb855047a65a13ca532d253210526868238a6513412186bfe8861117d600e2ad8484a41747fc90547638ec6023ac00c5910afe19f23b2c74b0bc21d92bffc23d2e115e963a788bf2f4a21c2bfec4af09b15fee31e88fca08f18ec31f89aea07f40dc81f8429208d5f462ad97d0afe320543c78774afdf27ec0448906afdb10b426d4989879a0f444c456098e96582247cc233047623e240cc3b306c22062b3ec63f2cf903de3c380f694d3150c2a08a68afcf038c4d55335875e4cd20d5c1ab26b15f8e2169210a833506443b47e78cbe1f9abecc74926f95bfe20793bcac2b1d4c328556f8c7a26aaa92c1a7266151ae06189e894cb18f4532541f8da21d2437b53f5a8d6522a969c2290e8139ce34d8348982349ac47147e7821e0de417e87e725d529160838794946f150c2a084ba9467004c41c8442945f094401f80a127e928ae12885a10bee51f48324a2394462602513ce731821288e0718902943f121c25446238bee11743114a0b850a0a9a4e3c5bb25f52646a9295a692c70d84bb949378b3e5852486d2d3011d238e2e196fe90e7166c46847898a4e5f8a0e8d7ef148a26441e8890d01c628dc3c480bb03a25f8c517854110e628cc4e388e312c608d40d384a101f6514c5138a1f0f0e24dc42097d8938f287c0158789003a036cbf78a45078a21cc5198a2303a25f8c51783ef07e20fcc1fa83f9094a486c25782d5145655d4a0b979b093d238e06c878890e71e2405d8a37132227a448641d18f1202ec51b890d132207444f48a328f132434bf78a4510e628cc3c488e30a5a14c4bfd48e38f122434012857f07e20fccbf388e31446030c169896303fe1294925849f1126287c2e297d091c75f9cbf7863314891e264398a3303a25f9cbf78a4507de426c31997ed14450746bf78a452fd628bc4c8890d01c614c44b18235034e03ec3c487a503a204d44e34873946e24344c897f113d22434bf78a4507ea21cc51785490a4e5fea439c90d146e090c4c8863d26ca507c9aa97ef2ade16647b28875259622c42de92e50bf221ac52288e307ca282c22d85332502258c36a8872941713f44c88a37121a4d5443a92cb25ca0aa42a797ef148a288c29b8773282a282abfdca230186258abf8ca372fce184cbf8541f921a090c51b8751132218f407197ef148a238c017802500560f9400e936526aa55bcaf8887510f616642dd92cb108221ac92e92e5272e03f404f85fd08c200d49408e6f0c4e14cc293889712c628bc25c941eaff3038cbfbc24301f55fd605d80faafe75dc416c5455848651542ac57f1932218f4a24890cafdf1bbc4fcc5910afe19fa49bc3f107ea4cb427689f9029a24dabf6c3f9143d5fae29197e2afd313d4a8084e8afcf0fbc1f98485116e288aa24c24326c91ebe0a683cf0f5e5122bf2c3f307ea28349dc8a48a4671d2c91957e387e60fd4aa84925924a259abf0d397108621cabefc6cb0a3d5f7609a87aaafb71494a1757d9a6da28aabebc223043a07ea91bd2370996444a492c925004a0fbc00e88f9012e0224bea903709963faabeac3f520855f4e3618d08a85f06dca1757d187f20fbc1f897cfa44240dc909c42d24255f36ac29267023a051abe5c66d09815f269e6935103f15f1e30e9364af8b091ca394e73876a3012608cc051822))))) (q (q (q (ReplayFast.packedGroup 6 0x5cfa430c69310c122ce12f825d07824caa003c00704ed0bbe46788171a8909de2c985810cfd001e4c689ad000e254c11b82770782261c4bf9403102a1ea497342af8b261604278867c84ef001c4d688fb12a6097c12e932b130e06944c688e70ea65cfc40a87a904ee524c4cc4277931a1d4c12f825d2656261c31989b701765c52003c9ad11ba0f1400382298c6603644db4007931a23ec47387532e7e20543c7825f28ce261c1e288df04b2093c12d825d133208a44db80bb293603e406f80e1000e22cc30d861705de1edc924911b2242449c15787d50f9e1dac93e827685df097c127825b04ba4a94935875f055e459c8c0827785de09da459c25904b609748bb914911664632114c8fb131a239c3a9973f1026228412083c50046163c2c486130e1e1bfc16a87072e5e193c0fe924b133a18dc113822924a21d0424f84e3084d239e4c6825f04ba0e8c99588ed130d23764c6825f04ba086cbb7898711ba269c47388ed874a25fa473c98d2bc223ea46ec25f04ba086cbb78987131a26b43a9825b049609244938953074e500c40887ef025e25fc1af95cd1306592cad789a2874307041d046fd8e9e4df237dc6fd0e2e1bea3c4c40f1082217c24787252c1d16464e994828b1b13749ca45878d761b043a0457f8996479a259c6970ba90fd61d98c3687e717e401d88d487e30ebc67743ef847208dc11a8b048743097c12e86eb07410dc611b823512150746aeb83da82f71d4cab8417782ee409c21691f682ef10ac214903080574eacb84401d86e207443a988dd003a00acc0089dd139a240c4c084f101c624b4017c08926f9009611e879f2bb10076c008025003a0fcc278809707e66004278855b09d605ecbed8177003a00bc0a1802b30020fd4523893b149204cc25786c521cd05de00e802f028605dc09983ef1fd6022448a84af12310fbe1f783f107ea5f54883842b21fd05dec0085910afe16342c38943128e12bc362817682f70074c00802f09e2050c2ad84eb0b2215fc2c6858707ea24940bd84b3128604d488889472fd619fa259c12d300213ac4fc97eb0966601c48a44b387de59041f883f52222295c48c84a10112297c2078fe682f760042788925003a00bc0a184eb00560fd4523893b029e23e4096911102f65f943cd89fb07561e9432943f391ba292c01598010b2215fc1f783f107e60fd44738133026a25244ba84ef14d61e240cd86c30cfe4e6453984af23b212cc8e848e794960dc4c0083f107ea239c535932d09de280c4a481d1123a1d4c95048e7949600acc0083ef07e2135427a87890336064c87190e10d8610a4875478989aa13d4525980109560dcc2c8857f02ee12bc53987890cfd237646e81d091c310b48e6437191c2293c1b8802b140e24844f5879d10f2239c53e948303a1239e470816b004a007404b8a4f124202244f1802f0ab6050c0998fea91c30744c00894d09e229f446ec02b29d90dc6c00836f06e2009400e8921012e074401588dd29da29f246ec371129a0fc41fa932d005600bc1f7801d149e05dc0448a6f20325f6c265813f2b91229680d842920450f96215842f23b90dc6527980106e20fc41fa932d07ca00acc0083ef07e20fd453791d923a21b0c259c42923d10f96c00933d0b2200bc1f983f527720c220bbc02b07de0fc41fa91d923a210ac80f402bb0021aa41f783f102ee239c0e8802b09e20f9453e8245135e2484a41887b263e49743ba807f010e12cc503940b05220a1c38c8319121e098a259c3e503a20d4c4f143e583a21d4c259824525ba21ec45088a513420f9432848a58966239c0e8824525ba21ec450925d263e1d4c015980107de0fc41f983e50ca218dc31e97fb093e037407e807f114a2614a05828705221c6418c8980914b0744259824525ba21ec450875307ca194431e835313010f961f288e70bbe175c25981d1048a4c7c0bb98010d520fbc1f8828f050e493438c83290632259a1f2d8010056502c25981d1048a4c7c1d192dd07ca22944c2890711c226e43c683a513e9229625988e703a2091496e887b24ba21e44319801005613bc1a9898113aa240c3ba81550d265fb2259c4b3300200ac278956f09de29ac0e887531356247495a88a71146229443192cb14e622c4138940b14061a4cbfe44b3b00200ac278956f11da0fd42778a6b03a21d4c47386a907ca0fbc1f883f30bb626ac48e82412fce12a4255848708b6237413882e513b21f7c043808325f610b43c79211241e03ec25784b3014228cc2fb83fe91bb600401584f103a2502c501835313b922964578817114a222cc00802b09e229f40e883f307ea4ee4509940312ea50bc9cc85291502296c1d48f4a8057009400e809703a205dc4a6875306a224a447a863d005612a44a089890fbe22b49ae8d7d0ca209c430985d7054e0b344cb402b82ee239cc00802f004a00ac00e848711ba128449f86c32fa123760e8817711ea09044a689290c7a1d4c46e88e730021aa41f283ef07e20fcc4a484ab263e5bbc76a936508b60e8c43d85db0bbe1e3492e892f0eea4fa41d492fb085a3d9490749bfa5de520a4cbc3ef07e6156c24284a493130394c0084eb11ce05dc2c8857f0b1a161c424936d09e2250a4b3c265121f1fe41b348e782ee24ec0e8980109e2292c4878243263e13bc52388e714aa0ecc4e648e7921e) (ReplayFast.packedGroup 6 0x75648585b514621c6c0ea45b5848616d238dc00709e213b451d8a1b2c1228a20eac90b04be097413b932b1412014c016825904b6006c499823b03aa0a9c2da8a3104921d642988f19145a15040d6871b05aa23e238dc00701c609dc1e8825f04b2096c12e82d9282e02ec36294532d0e0dd22dac0070c7a038c12c825d26aa4d9443d861324ba5fd416c41d58046006c04b415186ca53b2029c05311ee054400389770c7a257c12085b482a3097c12e82772656014c4ad8955074a257a029c05304be097413b932b1212247c4859403101a001c3a9871b0c7a05440d288db04b223fc09a87a303aa434485c829f061e5bc23d1c02d003605120eac7ff000e0f4412f825904b609748678eb121a2431c85c90f71fc60e0c2ce8061070e22120a8c151000e014c48f863d0bae559c485415180a6097c12e827726561c6a029c00703aa054411a80e304ee097c12e932b07a2096c029964b0f5e285453681a50a861e8c3b7880d11751e8e12f825b2c961e8c53648bbae7e0f6c3a783511ce62a0a3d1c149029e0d1c1b6894a8b6b24749c1405383aa054413b825f04ba4cac016801b00a6184c2da8a15140a05144ef82e9026a43422dad3cf000d014e0ea805304ee1cac2da87a314e916d62da81d48f5f08d419d47a38f4608d42da8a05284a277a3d1c27704be097499585b514291cae3ac93e08b6b08d40a8833ba706249400341d582a208d400380e304ee014c3ac825f04ba4cac4a08a35067602ec16a96d70a5a1c54a0b86cb0dbe28b42a081d513ee16d451d84f112661ebc4e145b5945a1504003863d07a21d2cb0e9429126613b451441d584be096cb2581d5120e0d2451488bb14760d44919433b846a09dc003825904ba0b64309863314424fc4061871d0e9624b451d82db920e27da0a8c25f04ba09dc99582db02a2282216dc3a705b50ab618990c480a70ab44af805304be097413b932b14120b6e1d589c2855b014c12f825d04ee4cac156895b074a2552156c25f04ba09dc9958053074e05461d889ba80a716d44a38053265e27da029c94704be097413b932b127e001c12f825b02a245a417480530c7a277a029c25f04b605448b482e911f60e0c1c08007055a251c4a6853f07a2014c17289490fbe1f7410c833b0e55014e4a3894d000e038c029861326ca247a029c25b000e23ec0758259223609dc377802904ba0b648bb85a105b6189c44b889f20da1f04a798e5b22e6014c8b842db84b2097416c8029003650da155d37b259a0b920a8c8fb000e0aac4a3894d05b6254c4b3894326f6205412f8259224e001c139894d0a7e09dc1e8824f043205340a88331233a25bc309863305aa41cc150829f007e46ac806859d2b764a7c3db87a311d21d7a4b7c25f04b2449c8d685a104ba0b6405d8755053e40349d3929e92cf097c12c825d04ee4cac4af8941121628d43a89015144218cc16c80bb26ed254e00382db05ba14fc1e8838112920ce24a6c2450472257a4a4c7550ea228d24a3c973128e001c518891b14f6038ca4d494784ee096412e80bb05b218cc52c80c3123516d62da891b0b6a28c44b9894714b2097c12e82772656284447d800704b6030cb6b906705ba29ec48e9402928f097c12d823704ba09dc9958a11034a096431982d90176246c0ea88152e7e0f6c3a783511ce629fa0eac7a903a916d62da894384be097413b932b265e250650481a512bd1e8e3aa93a701861e8a49fd32f141116d600385b501c624be997890a8b6b09dc2da8633265e257c51a8a210ea2405448547a3848a001c49d89768b6b096412e82d9017616d43d1895f2bc223da3d1c53f04be096cb25800707a208e40ea876f0f4a0524407834726f60db4514814f126516d63d1880d0b6a24ba49dc63d2e3924be9bd895e925b001c07183d104be096c8339073066e514a47dc92d11f628c44b98007123629ec97292cd280523ee496800704b20974497890b12be28d407182350ea24b943ef92cb0f1e228c07d88fb294924be003825904ba091499c88f712ee038c31e92e50fbe4b2c3c788a301f623ec6be492d84be097413b932b000e28444848a1512534b943ef892790fa4d52492c63d123924864f98907142d247640988a1102a1e3c003825904ba35f447d93e892330edcbee49158d961b44369968891a71d24b9f8d4511ed0e1e1c388d30711243e3618097054d241e12f825b06de39ca481c0411df523ee30980bb05b1234e15688d291f3050c0ff48f5a1860c44897433987060cdc19c92c891db09040bd48df81ca4df238dc90b12120e9c47b402b84821d4c01545238ea609049d58d448a0b0904b84448dac9613e2219c25904ba0b641d1858f00521154282891f14c628d44bb80e50482030c07d93a70f0e1c6c3a48841150a1234291843314e9141612c825d05b20e8c2c7802908aa141429188df1226248c47b890b0c7618749d248df91be25b44be895f0c3a239e120972e91bf030c11a88df0c760394b968f791481237e5338cdb144914161d18505078223b446f80c3046a239c5338a5d1c5a2892476c9131246245c9d088f68a0b23b4489891711ee242c48483710a0a4e0a476c8df018608d44738a25141e1d4cb8a48e78c760394b9680fb145a50343c348df92da25bc4af863b01ca10cc12095a12705148e2c0801b0a46209445b48dd8752)) (q (ReplayFast.packedGroup 6 0x1874ba3402984ee00a402982af078a25b2157c2af03a200a402983a311a6257cb9c8964855f00a40e8805311ee244c48d82af078a248a157c90b0e8a001c31e8581003623fc15788151026212445094071afa10c4309861d122214bc06c926d09090abe02983a304be096c1ee947506a20d4c4789329120900a60e882af00520dc448443a18d120d8cb0f4371834a014c1d18371121623fc3a983e1026a20543d481d28053001c07181d10c7a014c1d1825f0046096412d858907421bbc01495670ea65d1ca4d973f0bae166406180bf102a20343c792cb0eea4b94172807f00c217e4a0085bd054e225c44e889f11324a94935877b0f82223c97c827d2e4a0ca40169739085a10944e882e9225100b62f394ab011d00a602982d105a60e8411a82af038a00b40118029003628c44a085bf086639ba2dfca2503a214b400380e30c7a0f442c98581003619f493684f1120e121449989f708620534a1543a1855e07141e38052855f07140e8805307460abc1d088b313ae252c52087532e7e20543d481d48743014c1e08922855f0abc37781c513ad0abe0e8874507420ddc003863d00a60e8c1e883710cae244c48b890b0a8a03ac0d386d127ba0f84bf08619102a20344058849259622149ac93bd280a16fc15746578e8a0e841bb8053074623ac5168915034e5f72157c657055d23ae00380e30e8a18f402983a3049e5d1ca4d973f0c2a02f405f8815101a1ea43c78849259604a43ba92e505ca018497c87d50ed60fa4ae388ea92ef28241d088b3145a2904a4789d692970e844598a78923f014c1d1932e91a70f1402941d183a229ec416c05307464cbc51a41d193ea0744542805307460f1c51a83a10e92234c4fc8a7483a3298c4fa8977123e014c1e08a1513be28d40d281d109e22a0c27683612ee629b20e8c91f12ee08d4003863f00a60e8c4a5835f03a2577c40a878f109253ac3ba93bd029e0534044882c93af25544f7805307460f1c4e183a10e9235144eb89f9901e1b449d849f580a60f1425280072e86252c48f8a8513be28d4071874906be4df40448a4c93e7089c110975493d7169c33f407980f2578a4f1c0c3257527763a283610dea4f6cab4439d83821baca4684c5073923b61b088ec93ab261c0fc415382a6115c305871493a7091c98e81f68ba315342e849cd81de00c24ddc21302fd26e612192f687230e441e349b798a6337c6718cbb28f233924dad35f1ffa58e24d7c31904c903de072814f01121e2407b49ad82660d7c0a7964507b526ae11d808926c25c2a4d3c3c503fd20b641688e29347172cba649a186c259e4a51401d803a5e0a318c01d0c61267600e96ea81ff007407f45ed803a17b24ccc01d2f6d265e00e9786931b0074bd94989803a5a2a2e3c01d0b8d06fe00e81be85eb007417a4987803a2b9234ac01d0d29261600e93be930700749224981803a2dc24bfc01d269125f600e939292eb00749d74837803a20da4b7c01d25b1235e00e88d6840300741004967803a4b024adc01d24b5254e00e925882c300740b04031803a00c22cac01d0b2925362f09490929311842319178928f08f4b214943844e4b4a49fc74517f124b612083e291bb1d2446e46f98e921be2495c63d2c2924960488f7c924301eca98491d88be5e4a47dc245255d17162d385c48b6b1d3c2da48e98cda3aca45dc59d2b7d1f9612296468f4706ecba9471b8eaa5ca21e7c3cf2c39194e3a4911c8c9b0d5cb1145b586ca56ba2c7c2330ca50e0e1b187e4868f08ccb28433786c6588216dc665262d0abe12a92d684530e9460e41d5846e5a020d6c3632c49014e2da81ad1216014c997891a80a7007400381ad123e18f41148911121616d402982770b2616042c7858904921d642988f192eae0abc478823d2e3a184c8ff840711d106b645d85b500a609dc0ea824105b60cdc12487591e3229d42a081ad068e13b42788a6d2f4a2a0a1a3c05304ee0b6c19b85310482001c07183d112960cec0ff80bb05aa1e8cb659452867700b400d8142866f16d49978a7a85b709042da833a83ab08a451a81d5048608ec518871b126508a6029822904ed0756003863d04b2097416d82d90c2607549b28a3083ab0e0c12c825d05b2184c45d85b500a609dc12485311a5649540fe8a2d033e075445187ff066e4aaa0eac64d0bae075219bc0070c7a038c1e8825f04b64b2c3b788b1066e27dc4838347143628ec1a896848707014c29f8541146234ac51642db9442001c071827701760b5407d87870ffe0b6c30d88fb070614fc2a08a310e5628b247dc8bb0b6a014c13b825f255628b429591a88707001c31e92cb11624b943ff88e501c622ec2da83d107020e0c3b78067066e0e1c4fb88850f461d4451842db800e18f407180fb0f0e4b2c45892e5117616d41e8825f1eee46b495b83810e961dbc51d833705b523e68db949520e923a622d81ff03fa49449a888b68f5f4b2c45847a3800e038c029827707a2097c12d8531282e5a1ca2945b584ee1e8c12f825d2656001c3d785b50f46001c12f825b074a23fc4ef82410c7a2474b84835111d226d448393290d065c3c49548e986b20d6c49588db89e21a0a2dac7a311760e944ed88ff0b6a277a45dc7a304be097413b932b000e1ebe4848a151376090431e891d2e120d841a989208f4728d42c085892a5a) (q (ReplayFast.packedGroup 6 0x4132350c6a10ba912fe25f81469fa70f4c1184fd1826e0fe48d84f89809e24527a5c5792689144628885389db358e427c4eb3a11611849274eb1a3f240cc217920c9d3b472c83e8463237d27461ea816713a241a2737cdbf265e35fa728c8b70ca538b603e89869a231a640b44cc194b64eb261bc021093203c260ecc61198a3444a3c8d1897f3596459b813516952dc62d38703124d2b9660d8be906ae2ffa541c73315052a1650b96069507184452d4a818dd658aa53fc079084d29f601380f08d4f3df433e85790d4d29ee2e8891a8e1b541c18347058e0a1c3253cca5b0e811b963728fd3085e428252bd13d14ae43b253bc757122d29d60ac807c8dcb425484e842d1fa11b5667486d51725180630086e50b29152e2a586a10b2928365068dae8aab1a2c1ab855494e72b54545835915a129be6c38089172529b611f8a9094d7445c882842f1fdd1c36386874094d35b0c8874a67a0a6416c22e905494c707bc2aec55d0499297e4b9842494bb29748818fed0856442252eca5d085e10a47f34a5d9fca10b487d4a5b8d461a7c2ca460b8c161d0252cca772c31295e18b91a494ab44cc89d84292269293e099817c949b25bc09146bf8d7e1b243a04a4b9a760d5c6c54a25a12228948444a49815e03c2523c24703ed29060068e4f085e3dca51dd04b242a40ec214904092b33fdc51d8959200d28ee214842b201128a60c38191046105de0bb8a2923e128d67ec90849463089410f81fa945b07b40f18230945347f4217902890a7091c4294a25885e3f3a34ac6951211288e3838f7c94433df42ca4a1ba28e10bc7f94a178312065c1184a15930e08c2509c115006128462d88f88941f283c5458135150d283e0978133154d28361ab8d4094130d6c3414a07816a08c2502c9890a2d280ea6c8262940318ec642439399ca2dac1ac8cc0871b0e341c982d893ff19ac18349fd8c16116228ec9890a3906f60de81b90061277e0278183031a248c4ef80db03b6242a4fdc0b508ad27e610f93c093ef0f540ad823093eb03b425447cdaabe5b9a373c7890f99113e22786e72f32127a4f7c13306be1d541d8966c93bf001c491804f12fa036a4edc07700e608c24ebc063085a05d401b808e93a30e4c11849cfac7213124e1c027028526f648a89a383b608c24bbd4e506de41a24bac0b3046119de3e095be8a9b52dc33b40798a9a01e24b9c54d1345161e2a6858692df1534bbb496d8a9a59222ffc54d0bfd25962a697c092bf1534a8c49558a9a5f124a5c54d1379081e2a6820692831534a9d48278a9a209a499c54d2e1924be2a695da924f1534ba549238a9a5a5a334c54d0cd1247e2a6974e9237153480249178a9a463a48ac54d2bf1244e2a695f48cd7153433549118a9a51ca08dc54d0235243e2a689749217153496848378a9a20da484c54d12dd241e2a68ed88d7b153435e45ab8a9a16aa3a0c54d0e8108c62a6823087bf08dc1d383df266d241611b83b12ed6075247fc03f007a42da1c5c667071523de2e187b491e31ee4447954091d716c4a5a48e58b0a19f2469cce5081e338a459d505105d226623185e8908f00549b3482d951a0d4c5484791a54a534a3b1c04b02891b561aa8d40827b012c09e44c98992116226cc4d91855017e02f87628caf0a1c2ea46539ca236545c6836319c1151e1e985470eb21b844d145bf86120d3a07bc23b01ed164e06c81fe8a070d8cb8244d9ad8a304a157c69309b1093e1b0861d0ca500a6a30811524ae502c0a14023a54e4ee2003c02311fe008c127802900a60e8c4f783c5138625544ef8007139e128499789da849f093c281802313be1bbc01182ae8a07008c47f424f804600a425088ff0b260904281824e8b27008c4ef80230e8a164c43e855913b5164e02983a3102a4e0c01189c28b1351f4b924503848608ec5189743126510e63a2861d2949001e3a980530746001c06193a8886f1dfc77d43fdab7600e43db87bf0f7249ac3bd802d911e535c194802c86e35254bc4972484ef592c1ba40238b02164c011867c849f090c11a89728047014c16980290b02006c4838023049e09dc389926d05a20f144598485088a0dc45188973142229c448d8a01048250921b8c053074620b43a8932f1282257c09a9330849f008c25541d181c626e2011c02304b2096c00d86c509e2243a014c053074607440148371108e4cbc0e883fd06e228940148243000e18f49ba95c70b1250249b28007125210dc21c83eb01c6093c9aa89b913d2570c43a803500c616642dd886b0c4e4a0444b86d52efa12e4281458986e207441fe8a2526ea00a400387510c7a249c3ef88ad25ca529432885990b1211844f4437186e2242a2c4cf0d20da4a3a1fec02900a60e8c49781d10052001c31e824306e24d94512800701c60ff44dc863d288e21d496582e500c21ffc121875110fa071430c853f00a60e8c1e895f107d224544438977034a0e1a1feca25000e038c31e82432f8e16243ef82e525ca185430c87510a7e0ff4425879101fa03ec03088e50b7d0ff600380e30c7a090cbe385890fbe0b9497286150c321d4429f93752b8e0fac03483fd0b7e27a21fec2430ea20ff22dfc80300a60e8c00383d1049e00d4a9a8efb0da61dfc443977d070d1626121843390fa4f9a1b8c91f00510abe003863d00a60e8c4f789c3139e) (ReplayFast.packedGroup 6 0x5094243848d09da0654586923f261e3c34aa787b70ec239bc2488497208a288a737d4691cde51ce18b91a8a8d30c7c18990d8891b12341ba533fa67e5582350c41b0d41513e2e8899ca74f57149d3542598aa33ec56b942519bd1b8e3718302a86f07ac0ef8230a85f156c94149c3802e270aa14c5d10c89509612093e0a83319bca38439784620e5c94f540d89ba44c2a01c6df2f95486e991921b23f210bc88981cf215949360b081c3006213a403a8230986f009c61b521ba05e47d421792088fcf46cc8c8921b0fce485a833d0671b1947ee8fd8d77a49a0ecc1d28d76a7bb091c9ee53f196c22dcc1d48b62a3f747ec674466daabe5b9c1cd83990cda58ea9f0c63d26d54f7e0db8518a7bb07fc9819598a7b710bc2f4528388fa12aa471d28311c53f4e00796568e771ccc39c873b0a953bce7e983068f9b1f347794e6fa18e10548784dc59b8a39ba9e0c0b7072a0ada57bcaf7074e2ad29dfcc53191e0d8c5a7496d83da078c4b653bd861a0c647674a4b9496274a4c4c9890a3d370e6bf8dc306c233c29d9cddf06c2361a9d8ca0d0d0633a41ad8cc2a75f11ac29e5287815e28a26abc24b2e692836506835306c2355a862ca5b273d2c366bf8b0d1b8636ec4b18cf09497034c06689532629035652580d4997b36548628ce092eb02bc4ba40d58d0632f41ad8cde819f0354067895294ff109c53f801f038520b64168a7291c328ec37284632f9d108621084230b064a1a452c4eb08450f9647083e511492df69978b7ca12b008407890889a7752fc84a8b8b06aa34ea9d3c49504614e8638185869e5b3b441898f2ca727106c27a538ba2964202977c08904864bbcb0c460d872a18320b2c46f0c0e4aca077c16501dd4dde26e96b4a6db58e427a535d88c640da5d3d35d2d5e2e9c341536788ba4072077c0ef2db54d86b6e97031555415661590549acf359c7e6535dadaa362a470d1d511c240627f6c22b1fd92f1e9ae8bc717254d761b1835f1b5d4d668e99349a106118c8f6508fa11e47d29a2c0552afd2f1e1b08bc6a11747b484591d2a2b33c0c8ac532781a603344c253259246036a23dc5a108f64192898c66909810ad615a85949acb46fc2f49130981f303c6b2531f8c3a28ea306c60d0dd94b4e7fe92d2a5ef1c0c353c6a70e814b66389853ca5af244c2ca52d3ac721084af685cf06994b4652d8348a59b166c2cf91eea587015cba852c19a6e4b0cae352b7928a1d02957c63d26c94a7e8448308a51f523495397aaa5135c241f19281ad7638828fdccd7075234a26b2d1fb1aca0ebc6db4c2b985636341db8c12a4b70c5c8d35259878e493c29c4dc59b8a35fc1da8c1e98570ecc1d88c2aa49f2a0415d97aaa49b35841d68db0a48b5274b9d8cfea4675b3c01852159a8236a46d088611ac1484609a813316810fd61fa8ce117da0ed468543f587ea365c1db8c1487eb0ec41fa51ff9e1a451a8fcd1f9213547ee6078c1aa3f3073c88051f1a2524192887c223221d479e0f781e50461477618f8e5a95071ce454151d9861259dc4975089823242228dbc5ab0285235e37f85d111ad468e3ad87590cf529a6875913b062e468a533ca6714d2118423190fc88a3181c22851b18e021b7c4fe8484a35b5afc3338fd3823a04647e98304a34b181c22b519d803a14e28cac67f0c1759dc7be46078c0e182a8c7c9fd2bd2245a0bec12d02f9463628384c2a3034d1cbd0517986ca59c28bbc6751211182630686090d7d45ce2bc9520a2cf39f42318f5ea253011c89451498e424f7a897c49129de580a53cc3d514f13f660208fd8a25300fc021905283b316740ec5121876a357288ec22103ed446e8e091c9085246fa888c7330e6a1752786cf0d063e0c4c86d4f0da3560c5c87b487f90fe4a24786510f843a07da2dfc15b0b7d44261db86f6a20f1d1c37b5029847a441a17ac05305e93e0611e975e949f0d8c527494d8e962532320c66f2051113e320844e8f471d34992447388e63e02371c6e30f4528ce00380308ba309c42e84a2f87d628ca2bac3eb145d12e62ba84b8a20f18f49c5510584aa5df287fc23d2b6121b61e1886ca1f70eb49d9498184be2602868d0c9062e45aa867d0cf21a20ecc1da8bf4a1cf0d2cb37895a9b0b3614609948f1b19434667483b7182d433e6238db1076234a2338c6712c76499a4c2d66f1309352e1879494974f0d7c5d34a4b94960d4c6a550c586c20d5c69e50a19bfa34141b08d908dab1b545bed0a116da0d4c5be50a186b20d7c6615095a97e0d4c1af8b76a11711748f05089823a08c283acfbf08c63a52839d20b0632032a6b3d01908c64092605cc0b1ace33a41d58d609acf57441d88cd69817305cae88c0a87e30fc466542298452359a825d04b205d3e360858f6d1d7a0f4c7c65067874e35b282dc0b3056d41565f58cdf076a33fa825d209228a4dbc8fd5045801a598408550418e8e50642ac503d885247aa2a5c54b0e8111c61d98470a0771c6452e831f02ed40a61c7830488a702d42295015846e0f8a806c74d264e4c92804cf7d1a11401e39a8714a00b1d3c1ee5001a91a131454045d1812217427fcc97314fd28ae1f58a2a935b08f44d64ff78e921bd49ed94749fdf014c0fe81ff0096261a7f6c2230172256a302c60502153f9e1ea895b006208c408e834e93f706fc4fd4fd9808a)))) (q (q (ReplayFast.packedGroup 6 0x267627885650a6219cc3619517078a200402987590dfe26742e882d52b5e3fbc9e948018d8a06541e285650a6259140fe80d9009e4d4413d9417028655fc0888800ac8b06541e28759044e06cc0ed81b5036251bc13d95751a363df4ade9410900320041ba5317a5a64cb25bbccf11b822ddc5cd93171afd536e01f94db2b3d590eac58484ac831b14a30563b9df6504ca00433f867e3bcaa22d2a7291a5112b15c4f109554da60d39368a8ff11fca4b5373a53e0c240139592a5ef09c4048825b22ed344648b8d1093571adc28244ff90f6084c9b94385a5ee19ea0d7c0e30c7a26aa0bfc3650e961a2431e80e304760f440a785432e1e516c4088815101a1e744318219110a05fca3f80a309fe04341c28081010a06bab12c23b01121d3c1b2976726f9563607292790f121e1aa70d4e12eb15166b3783490cce16529fac5f905613f66020958c9e4344a47ec4e8da7ea3512480d4591255171ebb68f211d19169648085fb0b4a4a442e39796ac470d641af8cbea00f1cbc80355d7893e2d7e5af95d6ac43497c07c55b98e820d044b75287807256e212ec13b027209740188987250d587e50f945c939f1b0c2a647cd939e1f32ae8c53303fd564e03580f0a9df0894ae845af8b5e53ba8bdc45f22f548be31e9684a43f1c94ac950aba156487c22f922e8e1b15e42be870ca62f1d4c87f5199a2be10b48ab4d4989c24c5a306c66b0c1a1d025cfc0a1013e46625bbcd49173e05545bb561d8b7a09f2b0ad32f19c14b6e67f8cfb0c3a33c28ffc5a125b546ce82a931120cd25ce4b98426a0cf419c520d1ff076229023f3c061202d192e8e991f523660c343f3462d8c9633c22d7c27b0c5a18cc2d7560f81425de2b01c5e10d693a16742906892871c243808942abf3096c03d80308c03014c300457fa3a615fc87455f59b124cbc6ee55ed9bc24cbc6c65035afc640d2af4c27101225cd498e891aabc7118c42c55dfac72502c27948e58af223929d7ca5d063605da375c6eb275d4c2e36f930aabb730949978c12a75f52349d7851eaac311e49ce53d18e7613a292dc6672ac147feb688c128e631cc49e8512da4b644fa6acc35306c23562504ca091989424e786912d23fd114e28784529d673acc849523ba15a48ec23192208993047c26455d9844e089484496be899302d428a84c8941716142be85ef1415575e9ca82a683c325540f081fb044e4a7a0f0c1e113ee0c1235bc5e10d6d46ee8b09115062e46ea536c7e514d952de3f294b704762c12ae8c22b024603b2a5bc7e514da2e4a885c45d2215099e3e0826694db090c53649ffa96e27faae7c0a701e1483e1f383e9241d5736aeb8b3c9c0f14fc2a185451c0d513e38386ff0c5616b466090c50cce513aad8c5d1050954ee1aa8d46a9bb54ec67454c1827220da34ac62b0d2951ce8a291a9061e471a9ded0f51c5f51cc8a243fd8b3a0ff234ec69d2d8e051c7174d6f875e35ba7c0d4c12f421b0435d85fe9e5b44e42f491d2932f53744cb46a1a77a3cb225fc3651f0106ee0dd84be8c87190c35053c18c1e4f02509c25f14250e1e38f838686730f3419c46e78c761b9a9adc23526b50dc62d0837096e31c2c5b849bd809e26f22a6c5a70a99054e056815293bb0ecc4ee49998b5a26627fbc3b31fed13de27b857d2625280e01f8a02ab5f261c0fe4681822a1a04a0c8302ab43092417a557181ae016aab7cfed069555861838305023a4c12aa6c36d2e695506acc868102b62552716d24b24aa38b40fe483784e2024441b5505aa0a1a0a39dc72d0e7554ee1218ad4aa63090cb2f46018c020e7aa90cf03248154660618bd4aa0f015448a5505a77e0d945a54ab7ad9a5be457c83a7156d53be9ce827aa0532d9c65f8ce118ae40a468353a38e424e8aa75c7511b65536666995cf19c913deab181b709ed2bde57b8b08a99b178460654bf83d2077448554b787a60c0aa51c1bf1311527603895e487230f1c1e98390a937440c18b91b496472c8c5fb4b29849207da413c82703ed1bf607186fc932f001c781899696472f445f48b3920522f92577cacd15de2c8ca3c8b28a02310a4808439184620e443a05493822607fa011c0230609524603a80f0a9071bfc3838926a9031c849b2464f8e96193a53ed23d122a29f40a2547d849214bca1e54698492416e0fe930320b5044e0a1811303f950a601d80451fb9509602d8980a65750dc4235205819a034c01851218c1619f2833cccd19be0e9c5f5451da40a47d227bd3132ac6161428e427784ee13da5c4c225043e07da4adc0b12a990d3e4e1814312b604541a7433f867e0d041cb89430461136626c906717124482602c3d304512e261bb83af09b10fc6bba83a507662e22114c3f1180a289c11443f1944e0fc4602530d8bc25d72822c63d110d2736a14874081db03b44e64e6f8bfe5c7c3a04c0799c230541d58d5e94830e946034925a656521c0dc96be8c9735fc1d88c1e84f71b142d6867d0cca0b4c15f94610cf64cac31982a1051a533414f82cf05aa0d4473784ab094a12342768195261e07fc2c287070c2650942488497084e288c492805d001a290482281cd2d7a4c343db864b24d618f431c827aa84b05dc3728a5d2d7a0c7c0e7868317a218f43254e6f8b5a19f4332867b0c660a8414694cd28c20a7c16782d305aa184c1a884ab094a) (q (ReplayFast.packedGroup 6 0x2fb2667c3a70762333a67ac0bb05520b62541d3530f7e1e0c3db906d007e17dc0508441271a032427e95a493fb06440c39324884b239421249df9fda2a0c1a6496d88c65aa24afc5c91243169ca9648f18096064cb63489f8b3a56ec21688f08f0316742168063250d195e2e9807b1242109a312c81f0be7027c93287811136534c06483af280102d605a8a848a63169c3618531269d0fce3e9880907750f3e8d2802712bd031e3a085871a36080204dc09b08b61ac204dc09d05ae1fd4014809b23ae421c02081c5018e208c3c287c11206462c15c81cd2279031e01485eb0fea0b5c04d91d7259a3d7c8f783c500a60074ad38401204a10a48ef950109f612a4a4e939322ed026e04d802905ae027483f81c50dde0f143fa85eb23aa16641e782b9226600fc00e80c70f7e1eec3c1889b0192189c04c80a10be2473cae583f309550f3e83f82d9230a0a641e7963a87e712a4ae8941724aa4f544b643cf806a4062063c2d70572567c899409b8136027606c86b0813700a42f587f5259a1bbc0e2809b210a010432b91e32c764624ae591ea813700a42f587f5259a0b5c1e286ef113e0b6414c809b1f9a28d41f9906a81371bbc0e280410136189c46a889d085e1e0c481900281371bbc0e2856d0bf217cc2fa9003085e569c7ec8823103e002c04d809d0f0a226c063862501ea1924ad3881b24d610bc78a828725f624348b283cf29ad227e01485eb0fea4b3437781c513fa189c44e889f10421f04ad389df0cae3f340e6829920b9277e98087f5078a014c00e9417200e1cc427d86751212160c4ef49fd8bee17c498089df80521fd416b85eb078a014c00e941724aa07fc8f080b712da545c2a497af13ce03fc714805507ca3cb24b6d4a726ae13a427a4657814209d4a0993fc83c3270c990402983c200741e287f500524bd436e875712d907864ef87010dc21cd41e287f500524bd433a8053040219cc2ca87572e0e0b5c2f586b101b2574424281e1138627f4248865693bf00a497a83c50fea1d5c4ef496da5fe1c52413d505277e0d841af8b5a8053007427d83c500a619d4014870112ce0a042e6c69b264e4954c0440298bd61d5c34d86730cea1fd4b8383d5078a014c38a87410a6625fcb9180290b9a5054413837b2b0a00844b6828705b1209e1a1882701a60334873482780a655bc16c8055221d00a634d83d5264e60247398223043a08ac8878029104e4f4a5bbd0b72266132c89b48d78eae235a16bcb770b620b5a5bbc3c52b165744a7c4b2f8cce5504abf4b1d9ab2341a526c0fb2fee52da510c1392ab1280e7108daf165e516c65745eba9861d5c3fa83c50b4e014c2f5896713bf4c0438a482581b212aa3fac6330d630074255464b99d2332ca6e8ce719da33922dfc227223914c638487011efa4b5a16bc0d901a620920fdc74f0d6107860ff82d920b60adc12389c282271b84b13401d822614c400e89a682ab2bf46418d951b2606bc5c6415391ca16cc510401d8c96001c2508155022615943ac85310dde071493b82d72e0e0f14aba80d32fae07ec38a941702a63df411281b50362261c36e849f083e107403d9341003a259cbe584f90b2e169c2d9816b0b7e06740f0835113be280c8498b0d0fea178458e8df312c6364a3facd731bf637d46ca87f51aa5280e6818ccf197e218468049df9002482c065831f0086419434187bf0f7a1e5c4048fd1077a33d4bb98ad685af055429882d70e6126be0998a90933b4bd4845494b8e2a23942d9896690db2b6458c8a95135a2bf2400d1152216440239ed0d708ba434a353c5430a8237ba325c1130a620f142c984a485af044c29882d713e516968988a4c82ab044c29883c505aa07fa089c11302aa11b430192510aca14c416a957a87af352411843cda2961284ac4415582260f142b287590a623c643988715282e059436e81fd24a21284b59411382260b540aa439381da28a20aac113019a076c027815510020f1402985650eb214c4aba87310e2a505c47290091efa1b844b395990b66439c1c9891b054d0e4e1e285310e62044c06c95f713be11d2089c155078a014c2b287590a6239ac0fe81b302261c544728d1b12ce16cca084113a7320f14298856503fa06c4a5381b32496495473581551002014c0e295b30c66044c09d819309da25f425283932bf2127c2e2873d2b36513c1e68a6501aa0fe432543cd961a0f940bb86e512b232f4167809f1a6a280c38c43938c660f1425284ed0c5e18ac298856503fa089c0298759218a0e4c20f849712ce1a9a089c3c5273214c42b294a702aa2004089951724aa014cad78fef09f201542d282a682270f14317862b273214c42b281fd294e089c92a815500a61d64089801509f21cec27495e5256d044e1e285310aca044a1c9c0531c590556298899d02aa0364b2141558a621d641e2899d0e2a1b7433a86bb0e62014caba890909e2159443686c32b16270ca8b84eb0d5220043779645128a0a0415b81552b5e015416c4155824a071405d81db2dbe252c06e82cd22c62ddc905908b019634ec83989af12b229cc1c987bd0a861fec40483bb077a0f341be83d728a6053c0aa836696ef2ddcb238d3516ce341cb118d4f0049591e4f083e51afd34d61d28d351ad20d4c1f24b7782ee2ddab22c4f12a2e159425988a5093216ac44993d30285) (ReplayFast.packedGroup 6 0x17c4b0584871c553c067778fad1d8a3b6e0e794da9cab156c110822701760f4c16c94ff027e07dc2e38053012209c483382292a1a302c21486ef07025af4b0585530bc2121c43c868310c619cc33a93b529b2190c2ca85f11a2238ae7b2938d1dbd34460488e2b1e8504fe05d85c707a6566c09f8fc31dde3dd47a18d11085239547cf413f853e0f4cacd813f1e8e3b4c7b38f31061e34c67b6855b150504fe14f83d32b3602443508193027e3b6ca8e8eeb1f523d6c9c694db06561bbc0e283af1a6104fe0258ecf1e72536c0e28475027d3b6e04885bd00820f9c1298f011dbe02842fb8edb080223547ec881b075e41b43da93d92ef2195477184fd26313b6e2148e551db53c060258d110852064c78094db038a211c4494f019e023e42302c605045e042a789c46300820244ad38991103e0a5c7a385f31e25454e11a90ad88c64534afe94d3120650043a293350f4e4ad22dfc3a30b7e301a831c7390ab6525c24b971aa073156c279962b09e9405626e9532900f1d4c80a4793900e1e4a748c4dd1d2140de23092429d23463401395fa9c7f02f404080128a0f08dca8843cf8a0e11acaf983ce91ef0fa447b4cfd841621dc3d28cfc8a6f38fc81b84631fad120e979956502220dea172c63d05c907d623f855b03ea4b62162c59512ce17fc38a41e3a3c642b204cd1e108ba418c856848301320064019804f2206078c02490390b4217dc83287b70f7e4a943f187970a6e46d408282c522a604dc0e282bd23260294748816f23ed454e2ad9176858b46d41bb82fd25d6197c8c9921d244a0b14bd54537813200cc83185a123c211742418019009e440c0f190650f6e4a94ac2837725d60af48c94099a3c2117424190ad20c6116c04c918b2206078e18f91528133116c8f0845d20c6120c00690ad0b4217dc04c8007057a464c05282d123ee483c0e281f103c607b4881890b00863a4429b9065236a05ac3db87bf0cce4a943cb93f5026e0ddc080830b0062029c4fb520f801a4a6c05480a7142e14de0068f2c8133483c83185a123c211742419039007241943db845b23c242b4836855b01b6026429b520fa0c616848f0845d090640e401c90650f7e1e5c3db92a5215a17dc0e281f103ea440c8fb82bd2326029474893f5236a0ddc2ad9177026e0404ac2517782d605d48ad91d48a6f17dc29b84fd29f6110a8a9c2d123ed120e24190ada3c21174910846122ee42b2831d1e108ba116c83192210816457a831d1e108c211748319153059a4272831d1e108c2120cacb9062a3c7156ca9451e188b60ee491851df82ea2ce28d8c175026d462e0f89520a2ef116c9e649bd845e26f2667c053199d38b61f68e2c8c47167c31143978e6e0e5a483c22f120d18b6319862c86831ce41a04a2182ae2882014c35100513c861fb8f2094db086caec4a49a96e268e2a78a6c8ee701cc524461787d6483a280d35510ea4b2c97289e910f622843a894a50ee6534c93286170c7a19442cc88b104a616f43e7927d01c626e4a6b83d10a7e21f4443868f10825024945886b0a020fb42bb41e783ce08bc4d14381848a54c219cc38106713e36956928893e727cc7c6434facde55ba19dc33b069d459623593a6a26f1bfc8d843978cde0e5a88ec4df0659238e4718414a21741742f4907ea1af21d4965888107a21e84172814928392bae1a98aea847f08fc9f3508b80a6091cad7508781c6030c0d2935aa0e708cc11a8237152141be923859505020c1a6e0d1c72106073c874462d8c5a35fc6e086b1183e184c9e78c928c5b35fc6e086130c5a00746df8245255e324a6efcddf0e9a1d3c6c34ddf9bbe1d546c54a4d84864f145264d979b2e1d4c3a48e029b2f364c3a28d96963b2c746c9506ba7de141c2c59503098e57bc08d408d80c200ec2cf95a7085e16f440d85e5011a243497d926b0c9208ecb3994d6a0b710acaab94f5115140262fc91049fdf13bc9ca48c5ab4620e2363c42d0d8d227e234840a8dc702b40038049132e3cb44a98a2c8d8f018c01c9287249223149b7889f04761edc3a586c72f01008e953802327721b8a7f6d65b2a16127c399979a9fa30fc49f84f2dadbe52e4035806d14593c66112821f03f125de2d6807b0ba6109c27194e704b61b042ff85950cce25da78ac19522b6050400e8ea69cd711a477b4d498cca352271fd223209210ac9154e2d84ae546a40ec35f154500b640d8823103a49ac3be802c9c4338841cc473fa82e401c48447318e5a1ccc39c80c6845f0b340b98e2d032608ba2a6d51d1f8508be04882710e7e08bc15382d105aa169c36185ef0a9a17243988473093e51fa716d7011c5a11fc8374e2d812209c471682a705a20b5439889ce9c5b013ca5d4e298d8613ea004c00929ad38861e9821b044a06d4a834dfb850243126f7c0552b3616ccabf9273072651826b9c5ad2905354eb0a8d049a9f091c00383bf2f7e4c8406989528d0306d43408398872758ac0da83d3000e34d41c98247036a0efca1d4d3589e212a23f3c0ed09510e4e09c813b072519ae3f3916c867f19ac19f4d1186264f1a681c03f1c7e5c92503c25b2112281c919929e940f096c8448343140e00c2667c1bd2609235e46b863498131ce4399872d002a006468843418e5a0d044ff44898bc2038cbb484890fb105560aa8d7e980f301c6678c09074a))) (q (ReplayFast.packedGroup 6 0x393c0b78e5e812352cc00288eb000a562c75e81471e7a024400285b1080e3a52048c105062e167400294f9012201842ba82dd1f49051e0648fbb11d60012064c2a1040a09cc2d081fd000a09ec0a397250f7e1e5c3c182791dee116c16e80c91d7a3d5c18e85a103fa024472f8fa500c204ac2ba40c9807e0324a6d800f1ea63ae472b831d23610b762348004828f09ec0a38e9484f716a40024279a5860012139c00504e616a47df4273800a11e477b420585360812117c3eb01425652102c0050b523b9a0fed4a90009051e93d8004827f41ccb7a95cc8217064ca5e400d812602540184005a98a04fc0a38e6305320014085822f1d310016a628005027e051c73182992a463bac00680bb008207f47608f9b053e3d047ad830f1cb61edc3df87bb254a1e0c44d827b2f763f0c15d8f27040a454c77d41fd800a0b4c00680410176051ca628005027e398c14c8eeb1c620e8c04897bb1f861534a598f41062e041472d847b271a1edc7dd87450fc63c5caae8f5b25e20cac461827905f60bdc31e86592941051e0a3829f028e04fc0028f171cbd051e0fe8273028e07f41398ed1027e392c006827b1ebe2264b9284290f6e3d3c836807111263ab42658f551eae137408493c92a8e3d4a13dc2d3000909ce00282d303fa18140fe827b0ece001416882bb02d60244006859b07ce0f4c1ea804105ba09cc0c982f91c4e3bbc7668ea10c92191c04f85f92a5652cc767832b06220dc41b385e10d5634cc7ec966b11a90dc604f80910b7a0f243fb87fd254a53dc93787970f064fd432c865d00ca019c09b8621034a08d496442f984f607f43b3800d0082024400282d105ba064c15d827302d6553c2f487b70f7e1ef42f092a50f061fec1ec82f9296602441ec8f111d520dc404f93f51df60c74746836a85f30f4c1ea94b11e850b7617c800c84e7010404885bd0b360f542f2842903260ff42f186a90d561ab458e82732a9e1eec44d82dd1e56188c78f846b1e450b768a68ec51f3e132c7df8fb70ab61374279427380820f9c04883d51c4e3bbc7668ea1013e4534a958897113a49bc95287832bfa4fd477d8ee705ba09cc389966b1ab50ff644a88910f82226c0e68eef229a3b3213dd4c503fa024413882a7001a00141ea860501760aec16994bd08ea34ec214827b05f3116c1dc907484f70f541e994b104f60be404f80a11e3a3c7c0848f2285f3010404885bd0b360f9c1ea80c90efe1e0c3df959f1d9e3bbc7668ea106560c44a7b84cb197e2f9432a8ee72bce3b8a13dc3d3038a0f1c37787131dce3efc79182278bf247fa110c59b27d907f61658004827f00141658605001a5314a918005027e01fc3b38091085e16f403083d505a607f4777846325f652ac48641fd812207de21781738b7a01841fe413f81760244030803b07ce3bac09f80f505760b4cacf8f272f763f0c3db87bf0f76027c952926f0f06226c064812b215904fe05d82bb05a63c9cbdd8204800b04fc15f800504f650bc7ab4147821608bc73e400582e65314a91800d028e3dcc775804724921edc3f18005298a003477a8fb31f361db2002c3191e4e0d440488f41000a0cac1bc857105f1051e0b98351027e003428f876703fa1fe4302816b0326010405d83510442089c1ea81f7028e035426c85e10d061a842e344d981220f4c1ea96bd1da63cc4187832b1989051e77a8221044e02ec0fb83d307aa1cdc333830b004e1364387862b0c66051c60384572cc113661e98c0f299a13623fcc51f03fa05cc1a88767027e00341e98221044e0f543028193017601040fb94b10d5205ac2e38c050c6658aa0fec17306a21d9c09f86130442089c1ea87f90c0a02ec0fe81f7285e2aec59180c3205218cc4f94abb8d424ef20fec893017608841138847285e07f23fcc17306a21d9c1e983d508ea0c0a28fc3d307aa52c428f47379d5e132c7b5451f827e05cc302800d008202ec1a883d50a3e05ac3b3819328ca1aa427887370b8d1d9ea628f368e6f1a841e98221044e07dc6058ad315aa4ce455345c781223b4c798954f0ff20f6228fc61301220f5428f8f3106562a345768ae9157608f449d451f86a20f543508a7282e70b3c09fd4c5001a0f9c0488253027e05cc7b98fc31cc6167c01d80610a3e0b3415c94b31d325eec7938f41013e54dc2f981c5039e1d9c760810100aa051228fc00d1f86167c2a68f7307a6181477580bb08c60b648ff94ff1f523eeca6d855b076e2a0a0b9c13f298a003404882710a3e0a9c006813f0a3e181405d83d305b253fc2e381730b3616fc21795a70bd2208c7698ea11dbe1e1405096568b7f38ec7278e371db6395a28fd4b3052e0ae4166809107a60f5428f8e811cf239dc39b8e7c8a3f0ae4166859b0a3e16fc65c8f131c9532e604883d307aa26447218e4f1c8e1cde1868379065632e22dfc0911cce26447af451f87a60f548b384631eea3cac7a18d11061a0de465c413f85320a7c00694c52a4618141e980bb05b253fc09f85c70a3e3bac7b98fa91db63b0228fd4c5001a548c30283d301760b64a7f813f0b8e147c7ba8f471da63d9c757831d1a61147e00694c52a4618141e980bb05b253fc09f85c707aa16fc242851f29621a8228fc3d301760b64a7f85c7027e3c042ad8221044e07dc39b83d51caa3bd4333851f061614e401386ef056e) (q (ReplayFast.packedGroup 6 0x12ee2a085430caa19943338e931cf6043c74b84bb08d6214474788351c95187e30f97d31d35187e3778ebd1d3e167c2a285410a7e3a5c235855b0a4e1c047478a711c1e187c4bf8dd70b0e178470f4ebd9d7a460423e8e969d7b1c3c74b418f9d2e063c4758e86831f132c0228e93031e3a6c2d389cf0d861c043848890831f156c2cd83b908b611f42358e9f1d1e392c836881b0802569c2148e351d16527426e88e90b0e13ca0c2c0db030a063c3fe4eb98a8a150cbbf41e780da01ac0f34e7d859a3bb2055c0ad015639f2757ce391d8e3aec727845d08791b8e60889970dc638c424a84a29d5b5c9476b4ea98a8a150cb1e4ea18a8a150429f84a31c26149c7074e9988c2118c7bf4e95aa7e394a264c4dd0922108c70384c90aca01e2746c2871df93a06acf8ed69cab39bc72a4e7d9e365e3c7bf4e799dfa0a547294e779f1610b47294e6fa51a50d2733c4292869398e25194e90abe248a133c267105d397e237912e9caf010472ac59f28a1393e2a2854300c610ac2094e4b88ba10ea05ac0b10169391e2a2945d2f1a20e2721c733072e0d2a71dc0890bca4f2c0bc477f8c7a038c30a86190a7e27a44dc9355006a21d496587ff25ca0b94a9a8efb00c252843bf9105070d38de80c85e91fe128c65188d469c67351c98e4e3189e217c2716c2cf054d38ae282967f2b8d389e12097369a93001c09d818308f5351e0038095012611ea5cfc007093201c423d4b2386e619ea44ec079084517c600e867a84c7084c2f24169a98a16c4591958b080e1024455926d0032389c275953308d213ac00c8017002a19cc27894850c660074296875908b64c2c25085650386229400387310032561400b8015247e1aa437796951ab608c406381692d6e39cc4e685f11a8e22748b08d49173e38ac131954f063a445a715c7b7209248ac9b78063247238b48de4d49a1463f6c9b790b0913b48fc6b98d490c4e22743bd915f217e3fec4eb91569c4f1b145914d738b424e249244d5b8dba1c0ca0845d5a82e17541624d498b32457a6a3d13923d61674aa787bb1136189c8f64b23894216c43ac8b229a6700740a04d31ab76447a689cad719be33ecb968cf2879f04b417c4005800a0f3a162c00505893446002906a999300146a44731800a1cc2662c005236d2a160028a848dc700143714a07800a281a39fc0050e7d32e60028d729823001479649fd800a27f2602c005297d02d600280b492eb00144ba45a5800a16920a9c00502a50e160028384818f00140634531800a14c2601c00526e52dc600295b892e700144b9425d800a0972591c00522412c760028f8895db0014a83460d800a183234ac0050d292aee002932a939b00144e64a7f800a503253ec005286d29ee002924c94bf001453e4a2d800a39ba514c00522c9288e00293a0942f00148984165800a059250ac00514fd27ce0028a2c93b700148d24991800a42224b7c00523cd1826002860892cb00148ec4607800a181a228c00508a1182e002860a8a9700142a54941800a3fe2382c0050e0924ce0028b70925f00145144927800a285a491c00514bd247e0028a7a8d7f001435f491b800a288a429c00510a5245600289da80f3001403c4587800a161a489c00512dd17fe00285fe921f00144b24207800a081a485c005128124260028932912b00144974891800a249a3fec00512451fe60028f7c8fc7001448f479f800a246a3b6c00512291d9e002891285b7001416d411b800a046a3a0c005121d1cde002890a8d7b001448445ab800a16aa356c0050e8108c6002823087af00141eb46a18b8a00142b186df1226169c35e42278e321b944ac8227147519a600296770cd11966187831d21b6434c21490d48c93297418e83e48c470c3c18e90da8377009c68d867d03761162310c00523b2009c84a460584565b8219fc0052b0a593419f45ef800a25d415b45e584764f5a2f1c0172539171e147940a8b7f087c46045a9800a545c07891b68ae351b42f0921e8a9b08d411b8afc8a3f2d9c1a98b7889b3588c4f0447b800a091c50a442184e600c21fec1c5025e48445b343d9a4de10da1eac01905fe439a1e9c00523290f26248842086e3001426e82da86575a8c629426b862609aa17dd27327ba55fa17cd0f505ee0bec85c42f784f622ac877427b84f63f8c14c90b905f643d213dc27b05f10b763a2937084f709ec87c832b20a2118c17b82dd21710cae17b82cd21710be687b82f7053642e217bc2f921ee10bc13d90f92b7617a468982f721e10be617c827b21f2167c15090df0b4e1b0c14885ef218e172403090f10856556c9e3890d10360d5460842fb84f643e42ad82eb095212ac828848708d65c9487995a90f6d0be622d83b921e90bde13d90f905ee43bc96790f308c249dc82842f784f643e422e90f5021243ca16ec297050e437c4c890c684f750bc87a427986320c3418d90b484e7024c0ce420596e60ed459c41fd83fa081465d83b5199108161db83b11a8d07f65ff8be50766300a0b7c23b0f3e512a0a3c3d1208900262de80088193024c04a81bc812300143878f80800b024445580048123024400288eb1dcd024604894b3000a562c2d880c907a6102420394f91cc64e6c71b8e471c66116c2ce831720ca1efc3c181471c8653fc15d85be828f0014ac58e3707a6027c77d9657038a) (ReplayFast.packedGroup 6 0x38ec5e1450d8a8214fc6eb8a7107ee1a64a80873b1c3e064c2d3969888db15042a1853f1c0e37c42228e16871711b4301850d0b5a022c1c586652626529c42885130a2a014c2a584932d36256cb798017125e1fd434e438b88da180c1c5850d8b5a1c1c31a438b84d611b4045850d09260e2c22686030b5a19c438886ff00a6152a226c5430a7e11346e846718c0611b4bd0450d8c0611b42d6933f0c690e2e301846d0b5a5e8400387590dfe0804356408b8ab611aca68808b092a124c1c58125125e143404886708a1b1504104871d0a7e37e45d88d510a1a59cc2c38dfc8ce3022c2488e8905f609ac04684631f423ee47a284bb109e4a5c7278ea91cd20a3c787450f875e1eaa1c5ce8908d60e2c22a81092659115613585450a8637a41fc8dc6889b150c29f83f91be10e2e7448491265a11ac81c42fba4ae0e2c17d846b292e3a242a085430a7e1254248932d1b9e374428785610a4a27dc0a042fba4ae566c1c585410a860bec00b8455291a11344c68dce88ab199c39385450412085438e853f2626529c51784451b9633cc27684eb173a59a46e643c384d602342318fc087170e2c13583f71236566c333925704be0bec00a801700960f0c34d86710cfe1b843ab8a770c0e124c90184552e4211b451d46718b5a169c7e2842f1cd10f0e33394611a1223942d694c914750beeacd866724e60becabf83c3072619ea1c5c26b1236023423186a72b36495c2a085430a7e0e2ca46867114c2005c22684a109224cb470b444d8a8a15042a1853f089919c62a285410a8614fc24a80b1089b11647078e0509d6346a1c5c26b1236023423186a72b360ddc333811504be0104a538671088a1134588821f0e822c940e2924b2a6a0e2c1e18e4513d610bc7944b25822a5a540a24b11a4ae199c98981670ce208c4588819102812c4633892570cce4c4c0b38231049212a2353d59b24ae1a9c517ca2f002e02c4530cb2f24e528be333811524ae4c4c33886a502ce28bc2498495121e08c42b181910d8213ea517c4a308aa468c30346a78a8a1504a4686a71bd62636248932c923711ac1dc48518cca53f23b8c08d04d601042148e548aef23a44b9426b84d616c42bb8469080915de135857711d63f04ab0826a8aef09ac04688eb1f4e22ac7238ee884d709ac7c3456985960a9a25ac97309c61ab2135c26b0ad10bce235849100e2398a135c26b011a15dc1798e53011612d494242f385e63b5c04584b59c8e3dfa179c0350a8a14fc14d8f8b0b3210b47bd8ffd0ab6525c0848efd05e63a845308e1108b63dfc03085bd26ee185405084b51f0515de135808d077211ac7bf8e471dae0a64729857705363e2a2bbc42d1ef6125c74682f38b3200d42a28f7f28ba20e43b888350bee02841f5854104a60184a6b85bd145e0ca42bb81010caa0bcc4288f350e1227fa428c8512ec63d8a428c5451efe517441c87c11d325dc476b803f0b42419427383b71ec9102e2a08543187a1a9c0618b2484d709ac04685450a82150c29f840b1b9e37446e384a11b762c440618c230ecf14940db852b849207e2205c40b1f0e156c295853f081609ac75a8c25026a33e2295c26b08163ad42a0853f0ece21446eb852b0cf614fc2778ba3026633e2428c5410a4a38c45d0813319ed1d9e2058f8688f326344bf8583093e4f4427d85130b0d102e13585b1296a11e40e2808d03fe3afc01e88511dd21d9c2054851807a1d9c428891b1f4e11841698fc0923716c47528e61259e3e6475c882f0f8256ec7358fbc90a31d9c2d88ea51cc2139c7d392cf1f323ae441787851df60aec792476788b611a47d384e7af0a1f0c7844479811a53e422d847908d211dc27382c3039e3f047d38f6f2f0a20e43e082cb1dd204d49a944e788ee3afa163c31f2b390b0e2a2853f18421284612426b811a09ac2a085430a7e562c1618767092212641638ed704b201542d988511bae374420e841b2946045c2738a7d0289214602a856115da38c466247678a8a150429f8dc91b9614842928db91842030c58742c784d6562c2488f7f058e15a6a178f8e86bb11f48c042c7807e1c8c2a2821104121c742d08e9908763d9441c87850f823c2448c90648587562c7c3426b84d6562c7bd426bab160b0c2d3835d105e1f041638f8f04d63dfc23686031d925bec37f87110e0e014c3b397332f2a4cfc249891a86bb3aa475c8e78858f562c14d8eac8587562c2a28f8b0b7650d441787610efa1f0444682c31f1e16644288e53006a56ec76b8287052e21bc2f38efd1e9a0d7447142c3ab163e2ca1a826b1a663dfa135c829106a20bc3e085450a820284bc784431e3615a47c382c3058e389476b8f6304d63cd2699c60308da5bec7c348519f1650d441787c10b320a64740418fa86a3ae4732408d831e39b4046958b1d0d187e377867a8977197c0878a36811b023422d83b91d2d0236046861f1c6902360c784bb139e3a6c75e8e9f2b4e023440d8e750ec241b47278e4b1d16549c747461f831e042c73644bb9d7a063c73684bb10a2187c3898e9690a3150429f8df90d4e13b4699461f80a6151429f86df0e5637b430f89830b0d187e29f8d05031e39b43938209042a1c746fe9669176206548508e7e89773af474f818f1cda150429f84bb0c3e16cc7388e970ab614cc29387132842347c74183191cfd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150429f81f3042e31046eb83fb023e0bbc94195830a721bbc20581cf1d763d94763440b8a8a3ddc7b28f6885df047c29f8541042e07cc620826b1bae0fe46fc83f7086a12141698f6e823f085c2a0853f04d6375c1fc8df903e631042a28e0f092a124423582ef08f204bc7cc8665098e2f0c215811f124e3982177c2170a8214fc1358dd707f237e423582c381163afa10bc2ef0956149c23e846b011609ac04682171d763b1c2878e471d46273c761842f053238e210bc21705de12ac29385430a7e04bc09a867b1a2e13bc5b64217842e0bbc255846b08b60234135804108be139c2658fa2842f0bbc255852708fa11ac22d81f30a8614fc2568217187e0b0c20589cf08d9085e17786650956149c23e846b0116023410b8ebb1d8e391cbb88ea2842f12a41358135011a073c28b83fb05de1994255852708fa11ac22d9771042e1424285808b04d60fdc04691f10f6e273c83697851f5e3eac3b8842f1f26396424c849709ba249c2c384f8842f023413580410e46151410482170e3a3b847789761139e3d9477686f7085e1f1228bc2ef0956149c23e846b011a1c8c38e853f1bc2143c0e786f7119e205c6a28d868a1f022c135808d1d763b1c2cf891c89bf137c356447984d6132c7d84435811602340e78ebe85df12ac177844509510bbe0f9826b07ee1c8c38e853f090a4e1c3098633189a10d423c8e231b5a0bbc37a44798e524e9439487230e3a14fc9708db0886b1ca429f8ab118865d1c60b41f3811612ac0f9847d086907ce255845b038a09ac1fb85410a8614fc0f9846b0a5214ccbc58e1708be132c4e7846d1f8a5e8c21484dd1f4111b6046826b0082139c7d58fa30ee25e4222fc08b011a09ac02084e71d7507ce255826b07ee12142a081f3095614fc2228e1d1bae116c2368491092a124c04595eb0e521c9c38e845f036211e4b938e1e88f31a64360890f09d1117e2a0853f165a375c04581ff0746085438e8853178636a404492a1128e35541a88e84886b0b4c0ff440b811609ac1fb8ec72f4612f480a89cf1f420bee2148fc48423132c7ca41f3894e14fc2a285411c1e022c0f9846b1b36598c5de81ff0746085438e821121fe343a108c53f0a8a1504707808b2cc62ef40998d0e83e7150429f85451c1e06dc13583f7273207cc29486630a3107ce29f854504d602346f6845f08c60e2c0488fae81170bec108845b09460bec04582110716116c046826b08be118c7d7870f2a1e14f4205844d03e6014c2d694cb1312106c7f642118a1e022c13583f705f6102c21a86652626084400384790a2e19ec277814088f3045c3328529036e115424285ad10a2266492a924b083611e2108c5170a1e10d417d808b04d60fdc2a2853f1c260844331cd7b0909084629f82fb0a8a102c391821104121c742948c3b1232343a28bc50f0816022c13583f70a4e18cc242450f85f612aa22ac853027603b221ac12501160bec205843507724ee429f8d710e460844104871d2aa24f7c6ff850f186110d6045840b04d60fdc21a95510a2e121433182f0886b102c04593b905f6023413580410a7e11f42938529086a0b0c4b88c471886139c13583fb0816022c9dc959b07ce3e8c7d78f3b0976197c30a88550f62273c2ed8faa886b102c29382fb024a1c8c10882090e3a14fc21a81d30f4a1ea440788cd0dee388c9c28db0886b102c294852705f614fc626440b8a8214fc17d840b178604941048215042e375c71d8b2c88170bec2a0853f0a86385c39487270e3a13bc70f8dd72e4e387217dc5450a82150c17d840b086a13b4702443585f610d433284ed262510d604582fb0816049421a852109da115221ad3b91c62554427686708817102c25082fb1c62022c21a855b09da2794aa881250e460844104871d0a862794bd88df7277235bc3d544358116156c1c5440b89420bec718808d09da102a1c5c26b011a117c7d342fb8ab60bec250808b04d60fdc2a285410a8612141c5871110a2050433d93df09d638121c5c2fb094204942a285410412085410b838b1776372471d8b20871734ac0a042fb811609ac04682fb08be156c7d342fb85f615046de8543086a36ea17dc12505f61a74045814127be5ebc1c593128d3b14940a04435811605041c5d39909d619ea17dc5410412085410b8baf1c762c6a045c08b07160f0c21a82fb09421a740928209042a085c2a186a7003a19ec2758dbb175a38ec58c46a781160e2c1e1843505f612840a0869d8e521c9c38e854309da13c46dd8df32e4e37d2338c7230a8a0844104871d0a8630e4706850f1ae90bee21a85450a860bec0a084ed09e22c7c6e38d0d1c1638246cc842586c226aa17dc08b086a143421282fb04d60fdc2a28543003a38c433d934709d63c544e78bb9138611646e38d0d2f5e510c58f977107ca022438c830f1c91143691e8e312a2d109621288a50cf5109600e814109e2109221ac4a901160e2c1e1846d05f6150429f8493092a12442868435294e4cb46aa443588da04943938209042a1c7429f84451aa24cb483485130a2a161c49783511bfa10d45d8450d892a124c045838b07861434a5385130a2a111409282090e3a14fc2c3892f1bfa59cc5d8450d8a1a18d622284aa8a1b1244045838b078611b4092826b0a82082410a82170a7e37e42238dd7165a387428684e902ba) (ReplayFast.packedGroup 6 0x24dc4188e4a806f0b340454001806e1994be9800080071994045855b03ea525c380870909e6014c13440018002022c00182d503da0822001c08d03da02647bf810b105e20a43e0883500050266045800105160234214859f01323eac21d883910661f0494b811f1d523c2c14982891eba56fc776408d806e000404681f305170a2c214842b1cc90a2e0f68e7684130bec7c7408d806e07b4046808b08de34447c3408d811611bc01b8997042a10c40008429041100de00081ed006e022c7c1842908563ed472e808d052a3ee47828ea9105220d47258fa308de08544cb40ff88de1b8a000c03703da00047c180ff1f460a2c2cf845d042e10f47728e4f05323972145c08b05aa3ee210bc45d1c9620c4aad40ff806e0004045846f01fe39743718fb081ff00dc0f680011f06022c1668ee5008e168c4598e4e800307b4045800101fe394c75c882f0f82085c7c782cd2a5e3b5a001c08b0a8a15042fb978f08863e1c78d800303ea09ac1608f631d6a3b5c18f83c320c909a64bf84de842f0b54045418f8116116c240846f1f1e10ec7bf40ff800207b404580ff08b612042378f8f1efe10ec41992971d5250d41618efc81ff022c0e680490cca036c07f85651c625b7c23a96650e6d03fe0458049039a036c00385410a8614fc6e884a31bae138425e8f8701da27ca000c08b0002116c07f8049039a036c0c782158bd6273a0e6c0a701522a120c7c21501fe0a6477685450a82150c0e687b70ec241b42098411001615b4221820881ff085407f8665011619f436286c31eba063c732882f00761df4437951302d63b0c02789e6842b03fc3328214800303fc3328001042b166c2dd8e670ec22234a9e867c8003022c00087611036556c0f98e7c8413022c7d58fbd00bb11bc68840018a8a150c7278ea908261044000805d0ace100441187c1023e0854104821705120a7478542179dda0a5476542159d52063c1488e408413022c02496df000e066c0c481970ffa4f1cadf8031062e048479740ff8b2e16042d385b3041203fc7548e67031e3c2c77682172ab60a4c41186771eb903fe045853f0ec210f440d955b11525d6c71e8ee11d46241c47880ff08de076c6df82490e6d0826104845b0b4e16b40458fc5013234447de42098b6616b4733882f0f820824778808b1f8207d41358f7723ba3b1a104ce67105e1f042d9808b08ba08247d38ee103ea09ac7b491dd1d7508267338761111a20bc3e0877d0b76116c2d9857b0cca022c3938209042a1c74b028d1125664af477485130a2a1254023858707ae15941458e6104d2547cb34886e8517249c27d41ed8b62101c0454037811649dc01b410b9d523bf42a28f8b29c60a3c72940378216022c29f828b03da041c7c3855b03ea3d8c1648f350cce0bf41bc83710716394c417882b006e1f043b48a370ad6419476b95bd1e9a05d45b6437982160a2c0f6808b1f0e07d47b182c91e6a199c17e855b08fe041c2a2854302d60de476b83c3008641943ca87b7038a1d84836884d015628dc94d856f1ca6018c20c43c38b4216747c7808d1f150de633385430a7e16cc33e84ef1a2d0bf618f831b1dae56f47a642c98216022c14581ed1f0e07d47b18107062a197c25d88570fd61f0417e83791e360b247c782c11dae010cb8b438b8ab6022c2a183711ca63bfc7148f8a86e311fc608428b821612b4206808b04d60a2c25d884f252e3aa477e8e950a8a150c0318eff08323e2c2db89208517022c02781250a82150c29f8f3524ae0454acd9273265a0a2ca468e311c2d0b0e14a8f8a8517022cada81ed811649dc75a410b899612b408584bb10ae213c3e09297023d042e206808b021610ac727882f0ec21f0440d828b2b4e116c1618eab1d7e097c0f680512b763a8a0f6c55b1c9e1d8440d95a70b3610ac03f840d01160dc41c583c303da51fa1e1c5410a7e375a1c5c55b1c9e1d8440d95a708b6166c215807f011614f43878f851d5d07b622781ed1fda28a4056816086e3156c22d808b0a82150c29f8e17012238647638eaf0c3a02b470d854901b50b0e04585450a82150c027918b1e7e097c92b81152b362984996948d01da3812145c08b051609ac7de8f3f0b4e1b0ca30428b8116150429f8ec31d563afc4e785a70d86097c23f855b28fe1c043849063089a375c227854a82170a2c045810b05d63afa145c08b1c723984135c47f2315047e7338ea9023e0a8c10bcec32a7e3c2a08fcea91c9e390471c811f1cca10a40c7411f8b4e1b0c046828b1e2a51847348e3d1c9a3924023830f2e2d0236361808b2522120465c91728117047c2ad808a805f0d64017408b84d60b0c2658fb10cca022c7cc82171f7a023421483c3286a16b4417877d06e239844eb95491eb10dc613582c309963ec40458f99042e3ef42149435105e1f041b88ee911760a7c7ac437184d60b0c2658fb101163e6410b8fbd011a0b3c1e1421784d60b0c26581f31f61022e264808a811b09ac2cd808d008210a4737840083e71994be9408b83e63e9c04681f307165e14836881b01163afc0f9838b023e09ac1fb854109963ec41b88fbd139e1b0c10b801d19725cc424284ed2e2230ba1b8c11f0aca07cc1c5826b0b36569cbad8e6108523e64177c4dd279212641b842178ac6169c4e786c30dbe22420f9c55b023f022c135808d0a8a)) (q (ReplayFast.packedGroup 6 0xb3c16582cd057243b486f904f219a167c16484630c490b262cf840108b60ee4874403b808200ec0238fc885870b0c1648b3e86e337041554365afe20f821aecb8f06aa34fa197c7f5282d0bf638087090d590bee0a7823b01125632119c23306c62112155cc1505fa30b417d82ab2ee62aba17dcc1505f60aaa182c2a905bd0bf61558c15060a0d9417e8b40860b0aac1828c310fb63052182cc15055613b45a083650e9e08f41f18c1f0d6e30ca155c2ab16820cbc60a830529d90aae619832f186a25a44b58aaf06ba502c60a827117b218f407182ab07464f94603435d982a30041ae835317d90d76619832f11f62aba19cd3c324f10cbe6188c3518662abc60f84f1168230542758c2d029e05bc182c35f17d90bf62778c3505f70d845f642c9825e04d45b242c3825e04cc5f542c18fea0d7203ac0550b665dc403a814480d7064c035806d15750a764a18510852b5884b274293922e1afcad882a685171ccc34c897284bf1cf486e4185809e06148ac403980725c620f8c0d300b5076e27484990c0906ee24a95928363013c08a88372b55047eb1696de82331b0c2e285fb29be14c2089c12d07620be2080c02705fe0ada066c475054d031e24b96b480070aec16587110cce0f0418480cd0e265f3403981130e161c0c12f80c702be2644a8184750202063c5b88611068a1a8c00182a68203126c31040c785760b2c388866707820c2406680270e265f34acd811f05a201cc08990a70e161c0c1d1825f06da58ac0d881011aae031c45b8d5321424cbc60a8d5f2c6e3652080d62b06da0c2408c810124ce1bbc493819705460a3c60197bd092a58e424388b7161a22dc8b1930f225249243db87bb20da226c0dd8d73233653cc9159219085248d20ddc8b70c2e06ec8cd922d0bfa49bc8be8069244d06eea0085f7232d06c6089836d0e26047c1e092672b3615fa0afc5650499031e22b95f30af6031a066c0cd02270f04a5840cd819a19d408f82d10e26121433390a7022634bc25084912dce411a089c11f05a21c4c24283c10e261c2c33383092f9a044a066c11f05a21c4c242870b0e06199c12f815f019a12a42b283c10c41057e08f82d10e261214333870b0e06097c1839445004e2364063411f8cce0f0418480192529044e0138459231e15ec0dd40cd92fe111c53c4073878a03343338073060a0c240af81b12b36007c12389f70b7e00741b6963909e501cea0a81b500e603341b692570225033600f803680e706d4a0a80cd0b66169c04d866704be091c08981152a8204ec0578a130e8201cc1534113857a291a066c01f28c102760718a4c80eb19f400fc7f5078a1d5c00f81130a661b84029801d0516007c1c9809a803f027403a801f023e026c5c48d4713a5007e03a809d0eae4ae402986730cea0074066829b00aa0b5c04d828703b6401c38a873f2116175436e801f26ae107c24284a683b70274066809b03be022c49740cd8d76027404d824700ea0b643ab818712ea5adc6ad86ac80eb027402986730cea1d5c14981f103b6401c2f5809b019a5304497897d00ea1752149c293051e027414a4293813a0a4c14ac0531496026a149c09d0eae4ae4029804901360334123940b09de254ca5897311442108204ec29706e6014c00e809d05b2182415b89c303fe5744380828b8d7e260c2534147a6365f5c51840018002051a144c00121ad09a60008338843f000496442198002528210bc0010f5908460008218841300043b741f580021e820f9c001111107b6000888683cf0004442418f8e161c0c356411fa21e1c4caf5410b93061afa065c0cb10020c7c90540ff9426439a06dc24703f257ac1128e32805b01842de802c815b01b4a214099827611ea045c0550116498c12c85b30e62087c14d828714be026436080ad0cfe126c3fc40ad93061af4055c4990965026612c85b30e6219ec68d80990936054a04cc75909325c6a045c08b04b2015409c808d81da38c4254408b9e2a16cc0a0808b01361b0433f87f90936182a045c67b006f007427d40038b4e1fe42ca4001806e257c000808b006e49ec7bd86c30b4e3e64135847f139e3adc0018210806f0004045808d006e49dc7bd40378002023404580371d6e09ac7cc4037800202342658f951f320004046866501561b147ce8099085e00dc76e808b08fe0cbc6888fa1042e3e4a055c0370002023476e8f9d01163d447cc826b08fe3adc26588bb1f2a1edc0488d1120da02b2046c11f0216036c055809900fe00dc045842f01fe3e9c04682d51f8103fea9382a6815702ac06dc1ed02163e1a055c10b1f7a3c5408586c5013210bc0558fb109963afa055c08b0a8a150c26e90151b8e13cc27c8019004e128471880da8133026414f80aa813302640858f5881330264055c10b1cc1026608f80ab006e0004045809901fe3adc449819303ce211a07fc11f006e000405580991dba022c45d87b720da3e6407f847f012202b67c98e4b1f41026604581cd021601c405695390132224c0cb845b09020bbc75f915d11761edc8368fa708763f0208fc10b1f7902ae01b80010116047c2048f7b1dae01c4a9c80ab1126066c41c8eb51e9a1f0445d8f8a823f022c93b8e5282170bac0454099800e54e40248098815b02b472f40ab8116001ca9c80490156063c04cc953253638c45cf84a2811b) (q (ReplayFast.packedGroup 6 0x7641a4436984da013c02b804b0592005409d8543047e00a40e2845b06a200641b48ad516162c145488abf06aa1d143ad82490a5e13ac2508ae9287a2d7c5808afb12ca2bfc73981d9829e103c07586e70522455c0ec86e486d3150c09d82c906d22d3c6458c8109d6128464382fb19090da6136804b0592005409d8543047e1aa4014835107a218f428c8931173224d45c98b8b0e8a092429784eb094250f45af8b91171e2e1420794792dfe1b4c8ab92c106d221240f685a10c2a1fdc34686910f691466071826d009e015c02582c90276150c11f802906a2049400c823b0a3e10643a28db11b1a13ac28c8da68a3f08ec071835101fa17945378d3b0eb6092429784a1287a36044b28e7306f609c492a954b05a64de220cc63d0f0e1e3c96588ad0a820b9211fc029024a10645ca8c8d160e36d411d80e3047e36b42758d890a32368a11fcb0701c608fc43d925d0bca362220cc0290a3e0d7c11e8c6115c6038c2a484191a4915262758cfb0a32346228fca9f179a2dbc5ac851f0e920eccb9f881510fa21242a484eb09422e945e096ff177d15262ac8bc48a8b58bc8bc8b6f06c22f2a2a1c13b005219ea2a0c271054e175c328453f849214bc981451f848208ec5ca45138c7a038c49f80fb0f1e22b449586510e9636da288c5110a25145e1e0867a86af0d5cb188c6d0d050d5e6338c5306ae323a289cd4319d60d5c6d945119ab22822164c2c929860b241a8804b00ae09b400d80150a26144428b84ab0a3e04ec276867b1b862d7c2ad8177289e503c603451f8a2e0b2432945178956144c28b851106a20b2433d8057009e09b400d944f05b21cac8a5822c8a2f145c01481408a23144428bc2c90cf5144615d82d307460b241a8804b00ae013c13680150dde0f041e281410a2213b45af8517044e370a28bc3a3024a147c29b96ad0a2e08dc1f088150f52060499b80c315e514de2ad88e08a3f0e8c2ad88e1182623846ae8c81210e2bea28bcbeb06c230a2288c1250a2e147c09285370a2214fc40a87a90a82060499b80c315e91506622836117e914fe1f09383250114de6b08c171916421c582451f8a2e0e0428f932f18362f5460c8aab2d764abcaf189e88a3f4cbc28f81a5266653ac998451f95e231bca358d628a2f0aac8508517265e428228bcd952c6a357a289c351009609b41538015050a2394164c35105921b0c2898015009609b415382850d2e160cb47804f002e1d5c1fd818f2b621b84a084513802a0b241a8804b04da1b0c1538f3305090b26361869b06a2012c02b804f024a09b400a82a704e21b0425584f109d60b2414986370282142401497a1139a156c2498531045a0b646cb85130746147c43695dd2e7d0b2600a826d00960d4425584eb16be1a6c36082a7050209c402b804f0066006400b873525ee156c34d918122c61b2c27584f1024a050428481c50a2e365c289851f0a620b641d1886d27525cfc071880d25960b9416f8e031a0e2ecc1648ff68a630aeca34451f971a2bf46c78d7f0476038c28cc14f1c75145e25285650ab61cd43658351045a12544ed92511c864aa469587cb02920e8c28b88e11902362457d8d8d0c3a1d141ff45178a2e14641af851f174a2ea43a9861d07fe2a4a28fc7190dca352c51d45198a3e14645b283791475147e56b8ae3263e2b9a28cc23d01c638ec67d92db0ea60ffa28bc51706be315455c80890a6d145e5ac8a8916ba0904bce451598de324462990fb1915144e62b8c8306be2d4a288c237048a09043f2813b1561143e11b8241154d13664f084d90a3d060e3fc82f0807700ec3f48ff5006a417a056c183015914260a0801f268d010e08c88ff00864172273cf21007a102491f44e18eea316201ed12920be00f485d44df8b760882264c3fd05f112f6120848085ef0aac0a083fd05ed12ee34d8984804b053c01244a78cd2131a08dd64d023510ee21d87b485171d5c14592f689031d24bd3941e88f318a43078a2880d7064c025806b012d11b636087091df1117e17c96f1063a0c4489344598cce000c33f4075822e199403a43fb8dfe0fea227c1ff26460aaa226d139061a44aa223c053293e11ea221c1410586046221fc1412ba6046221ec38107de305a21dc6850d9a1d0c0f39600886b011ca144421808a010cb084419848634b467d8c6116de4f9c071925f0bc9104e56a8ceb18a63b546744411abd64c52206c6c90eb90c0e1819419060d102e356838f11290f5e3cf82a686f32dbc30e8b7285934a4c8a64119a1d2046447590e0823304641eb90ec8233046482782eb21d104662cf861321d2118c08c82c9081a3f841bc8299216e102ca6d81c52b924b62206c2c921d604642178899059642da205c2c921d643a47f090e505e6438c214846308250b261518fe1059210ac4af90e28593226420541198592046420842c982323f8416490b708c6010487490eb081a10a487182f321ca02842fb88c5078610fa08cc2c9216e118c08c93db21d5103623182c908250466029811921d10b26020829b21d60b24217840c882717a485b441185463f82206c2991fc1102e14d90b687f71c1c35643d7a85e43a21c5c0070af2160c6fd4379a1d60de4870804121da0a6485b954f0f6e41b444c842921c602ec1c590e5090a51741e1c55b143d0e2e17990e886f34e3c23b90e88593) (ReplayFast.packedGroup 6 0x1d2437781df072647ec66b8ae1027204ec00384552816330c2778cf91a2e21846928d1f2e7206dc2c08d0e88ab077c1c98e3123f633a41388e3115c2317c071973f101a4b2c1728d24865f0d84a7641df83be19ea12ec491090902669ca815d027204ec003807b1ffa03b404c41df827204ec718800703be024c3f38d4883bf077c09c813b1c62001caef84f304fe261c12e8455282a26d20efc139027638c400384f303be0cbc22a84a8865f13cc003898701de12a20efce3109e653942bc81df03ba06dc19794a72e3515e6a728187048e001c49789150f3e25f42bc85830b0a02c49e893992631163e47284268b0303b4497457da816255a28ac57d0a2914262848d1a88f311ac23c457b845616fa139c15904e5011e12988f6807b3c8401e4039808e00e21eac02707a915be2d886b887170db41c5456d881214721ccd471036a19bc1cc425b84b641ba2b5ca071de515862308a8284b309644a5415384b2054a0e0c1c10dd5157e1d191b28a9718bc34a4549845633222a1c04f13f9146e4ff83450815108e25984ef0845146691b92208a2b162c3338cc0899310e449f88a301764b2c9f182d88947187424ed1492e39114e9a58cfd0aa505be04497d9042605ba226cd45076a331c2c7410b82162edc5c6844d03aa2a545c695e117611066173924e8677106415542f78d0a079a0eacb9b171a2a541208bb302162edc5a981d5089a24020eaca9516a6038c5c682411766075407e925d1026114c9c141d585ee2ecc2f08bb500fe13645a982f706a22ecc54a8b8d02162edc3a2869b02c6114c9d48541017609b4165828703aa0cecad0445382162edc226c3b316cd0bde5d98a95171a042c5db87450a0a204440a881310c61e3c4508b530eea5d1495a842f176a0bdca7c855b23a50bde5a98b8d04822ecc0858bb706de2de45b383b3120210b49da84eb1759042e5c6810b01362a540eacbb305562d9c1d893851026228440692cb102a1e3c3a98b530c7a22c495a877504e2175c03f82a705960bda085c10b06ea2a540858bb5171a2ecc1a8844d003a0aac403880d259620443f78b6707620ff44b18321175a0b9cb25942316a5042e2268b6717362e341a88bb3152a00ac5d5801d0556201c40a87a9127a07545d786df021511365c6835129da2ec220cc14109910a4e2d8964080f31244251845329d215842af8079124509ee8bc8bcf06c22dca054c35104c20c6422f40a7a536029c0548927297108fe18e831904f507b662a954b19e507665758afa803704ec01481d903da146411f829300360d7c55c423f98ca0d7c648401b824a0b2409d80290a8608fc0ec81ed0a321d44b0c887910b621dc4458881102e10644d1851b20820d44136801b0a8607b409d802903b21464149835906be313c02782c9047e1d44b0c8881102e2374628812510f2216c43b888b08320e8c0da86e9089a21ec92e854f0c260b64268849d20d2493c62d84af18b9127602582a7002a015c02786d9072a127424284a90926152224eca7d01ba179462a429384da013c164801b0276150c11f81d9134607b40148519024a1d44b0c887910b621dc4458881102e106428d83a30a9e0d4428a8c53036a1ba418c83552dd2319c820861305b20a4c226c2910bda0c0473942938d3612b46298017002a012c02b804f089a14a40f58c89095e321c834816709d227441ca86c105261274969444da91a121422688d92782152636082928a371c84378936488334dec6489477220e134464486cb083114665a78b4b16ba0a261d9932e83db09b402582c90276150c11f81d90ea200a41a88125051207b410589a30a324cbc5484519a65e586443c943310b61b2c36884d11606106625685290a350a261a8828908322074573441986a2082a144cb0b0417038c28f41ed859204ec2a1823f0c7a07643a889a30d52116c092820b0426038c07481ed07662a44b0c88792aee4d8c42c879d02f210bcb5441ed8c7a0f443a88a8b2c3221e443e957726c61e74378817903da21642dc92fa841709b402582c90276150c11f863d03b21d444d186a9038a116c1a88125006610642a4854b076614645458a732c321a6c14495770416176c52c8567a5f621622a5c63d0ea2268c1a8851f15aa2a44b0c83552aee2ba442c869b051210bc1058a588a9309b40258351059204ec2a1823f03b2152457d851f9daa4d542eb851f10e91526136804b06a20b2409d8543047e07643a884191346071422d803307662b5c28cc3a92ff20da69aa92af10ea54d49fd41d984da013c02582c90276150c11f802906a20da43a981d90a32038c20c85410a9217942a583a30a7f14fc922454b86d209b40258351009e0b2409d8543047e076401485190a821d4c07184190a9217941af8cf88a930e8c7e8853f17920ecc5b6454181c609043a9973f120220342eb851fa59623f4153451984821d4c28c8b4b16ae2d741d984a12e7e2d449d58b548a330d7c62f84eb0942316c62a82fb18b107661b4813b03b22ae41af8a8883b30da4164813b0a8608fc1a8801903b22a2c54e83530eb6092429784eb09422a34a1e8a991526259454b8e732dfe03ac138884b0fc20b920ecc26d009e015c02582c9002a04ec2a1823f0ea6071422d835100320d7c1ac8ae115a21d6c124852f09d6128434d943d16be2b7456b896515b6)))) (q (q (ReplayFast.packedGroup 6 0x127c3978735298a00c494a4637881227e2149c29300ae01f493942938c6e13c400384ef2c5622ac254846905264a542d88667081200544bf95d68c6f08ac1b98409033918a62788477095500c600a8017003200c2312c70512de14e2310d48120810b0e16182f88c370f1c11482f88c2f314c5a7812d17a90cae5f1832a8c235ed4612460f93ba0ecc9d1460b9cae22a47e64603876a127227fc9f5017112e68b0906108c6454222ccbc9265e2e62184c08909fd06ae2fb85bb07d216643da806307d241b43af84b903565de215bc5b108b10ad615b82b506110eee04f83bb2a690c069c8941e84cf4d6422d8a65059e0afc252848709225314180860b2106476c8f591872272408413394e28603116c2528a6526b212441518609060240f48ed4301a6b20b4c532935908b6180c25580b508ae34ac15184910926001c03f83011a42183a180c3012f41183e0ff8dc1155a304c61486fd17ad182e532935908b640648ea84a50c1620bc3e095bb059e44ca305c4870922538c8e64609a85e474a302c8f52279013618e830f21b900c6ad88031009a0a9a1bcc379021518062fe8be916720d645f245fd8bfa2cf41a98b3a8bfb0d7c1aa8bfe8bf708443ef82e48b7f570469c85be8bdb260c35e43bd81c624b471383bd10191716b46812f02662fd20fdc1fb117a54422e1c7090cf516fe96892f48b73090411b8ab28b6b18ec96293968843108485d45ab9fca0c5c80745a3a6b20dc22cac63d0e9619422c1c141032216aa2c0c983031d15ee0a081c88af303644d344ff8486586427f8a588ae7050462581188acf01f498a45518e2e1c84328420184020fea1f9cc81079f53b464b42f5803a5082110c5bd0441085e3fc954883930edc1e7410d80fa091c13989d3012a0bd2060c141141e0462051c7530aa20d6406088132e7e053c12083cb01c6085c1be80a28183038c3a9925d0fba22842f2877505ca5294495861b0011028e2a8835f0ace030442f878b014503062a887530f3a218c051925d0f1e204c45681c92e7d028e1e5824101c6053c1af85670412028c96582e5108209541ac85e527d21dd4060808107e651343e487c724ca0ac4975857326ea1dac471810d09ad0fce34885c309b50eee30e83f327e907261e5824101c6053c2a8835f0ace082405192cb05ca0d643a994a5087224ac9fa87d30f9e202493e83bb29ae07240bc45678ea61e1c40688a327d25cfca52843901860fcca69455181c61d4c31e82410a0a4daca2d8e2726fa05ec408880d0c3602243f992cb05ca16f400485e7285a2234134879082ff16d40bf454b815e02dc24f412382ae048a007c5a326a61e543df800f0f06118c9fe442b88564044809442b885610bc8dc45138b6655f227bc46f093d12ce1088802894f069c226447b81c608d46a283b508ab20542a0878f284d104e11a80c30a250ef69658cf505c5075671881d4873f18ec3a8943e860318bc315854b11ae12ca174c5ad07a50ade2c58301056d04f623a9443180a04f216bc39f22221802160c11528de0a5603e814484bf02ec03f82948237046c25341e591624edc17141b380fa292a09cce31104a01f47188139074633a41608871100a06cc1c98d6104be36a40f2966284bf4aaca1c82e7267a35020d9ce311b5e0b0443588c302720e8c0d98db125fa1b4c12f42c19c6204e416083c51b610b0671882d70c3e0e4c6b083bd1b5207962948e311b220e4c6b0813903ca33a42098d4129620ba46c394f907f20b0447c441380fa091ca05857b13ed0ef645f84ef1b410b5e16b80db80fa036a16bc1391c6233a40d98db106da35041b98daf0fe2097e1df8d6083670f1409cce3119d201f452381b7048e42940ff8e31160a07140b581b3077a1bbc2998d9105ae0304387922500e6007c68d95c50272097c47c9495099642aa1dec07d148e06dc12390a5268638c433d84ef242a561499e41b380fa291c1238e3103660b5c718824700fa291c0d984091d4e4c720d9c1b7214a4d0c0d98d77244a42320d9c1b3036e42940ff85331b2248940ff85330e1e01cc00f83bd1a36115a1ded08d14ce0c5483d88f908ba41da1b4d6ed0af1081e103807d0d8a13e210ac4990949081e03e8207104a13ac146848c840f01f4adb41df9fae4d74824413ba3ee45c40b990268273299c7598105062a04dc3c983bc813313dc9ef407d832a08540ef801f06d20e4c354816b032601f4ad982d51c5a026416982cf00760234922813b0272470480b91c90dae234209dd13f228e3fcc4399140827308541b4819303be56cc7168099011a0b5418781930276085471695b3072658aca17845b211617a4bbd91a6811b104c0bb407d80fa091c00381390276023410344138e320c641f2407d83be0e4c1238187003e4d1c2f786c1032604ec00384132ee2022c3fc847b050e5c7c03e44138326085415394c105b10da60ef839306d213bc00f8139027638c40038d2919de33746328cff1a3a1d54122967d19da345469180ed036e24ba1b4c36903be11543a383931c6207149978ad529ba27146658c5319d61b4c95793090efd0da60ef839308aa1aa437792450e8e049471881c50af2154443d925d11420da41d48ad529ba314c20980e30872176c2b389b886d3332c5698c51048a5fe43ba8439006a0da22bccceb0752336222ace3119d2) (ReplayFast.packedGroup 6 0xd0631e83bc807310d401c8420860f0b442d783070772401a183c28d05a218c41cd80731e060d04333830729e21b8435f86ad0eb213ea1cdc6e1057a0e6a318c6b1095613b47819585051a592ca2f42958626434a003c007052916060038580856b001c15a45bf800e16fa2f6c0070bd90036003800c8403001c1004515800e145204cc0070131181600392048bab001c2ea41b3800e06ca064c00701910b1600382c4837b001c0de45a1800e1cc22cdc00713bd160e00394ee8af3001ca274577800e4b42076c00701d9142e0038a7a819f001c06744b7800e431223ec007233911b60038fe6889f001c4fd4441800e275221dc00714b510ae0038a048833001c31841bf800e06fa1f5c007130d0f7e00389828707001c4bf433d800e1af2161c00712cd09d6003895282c3001c0b0414594ba0c5c1174079adb23232026ca57009a1812029c6652fd10016817800511d6409a002c00500f20a5c7f9400580a640bc2ad80791fe65314022859b07ee0cf47e7814505f2132c81685b308da532c33282c3000a40cc759975b2056028413a414580f23fcc02a8143828a022c2c1405380f23fcc1c182f900aa014c14a81b30cf65dc44e1951702861b043fc8111205e29f424d80f08707014c14a80791fe6132c81686652ee1001688e8004858705dc80a84dd004215da13ac5f71036207c836889b088209d427e9580812349cc03e957e80f30cf47e794c5008a0b0c3e08079205e11f4235855b206610548154079a05e0cf4a62804505861f047e783f70ab602448198899082a01e40bb433d85d640ba03cc07920550c861f392df1cad0b0e2ce95bb2b3e3f3a0efc1df089d0a560d9809a845f10ac8da91af085a403a108d30727cd081e0a082c2806f36241038de519f608bc5d28211006e0ecc19042079b12084400e822f174a081c67d835f0ae508be10884f1006d08461178211174a36241af8cfa842300dc1088d88806f378c01b8c271b120cf414a8ddd2c1a33ea19ec037040e5ae42b9429599f636245898de312c613b46e94037806e38c414a822f845e377214ac0d5006e38c4103824700fa056c46095de806f5ae46f180371bca362414a83b319f50a565d29005047a59d4a8a4207840e0e8cafa8d89052a0cf42788ba4867b081c14a83a319f60c864d684eb1ba50a566f182951bca33ec1908e31174a0e0c6c44321852a378c67d820707460d4461381351b120f1c8028905102237643f7841906410a5667d820706a200746138135078236246b596ad07bd08bea768d88840f0d441178c271b12081c71894ed1bb9081e5d28d8919f604cc1178c27067a0be41038294867b0e941d98d6b03f2379214ac23d045e309c1a883db102a21f414a8ddd0eaa586214acd2b003a37642408de4845f33ec11783b11b1108be0e28cfb026a508417c41f980e6519a0f1c12502da07e20c2d4c5054d051e0a6868f03ce197419e412b8c2a10ea087c07d028d03d607a8477228903d61dc9144808b04ac818810f008a47242d7920d030a451c90480f523ee118ca9786970f8205dc2ad8109082a48020c2c0450af104ae022869c821f0a548484047840e0612022d209008e0be407a91f7052a4244087846b240202842ad81e3045e011420a87851e1204ac1f5804705f203d48fb804507ce0a1c14c91752062094c0308012882b20e4b0f43eb852a4244087822f008e0be48a3831d2412156c235856124010a56087847f2411078e11780f523ee011c17c846303c64244904805d0996481a117c6b92419043e20a84aa81eb23ac90440478b4222ac34a920d01ea078c900869120621684143917500c2094c1669091006a011c1f58487093208bc20a84ab090a0a548d5810f240e1374ab184f50a1624ba20ac55b24110fae25298030951011e8fb859f0bee02841f5903100c2094c01a91fd02ee395c40d876120da1d7c02392a32ef212dc32a84d52626481a07ac6912062168434a920d050e45d403082cd212200d47b884310cee03cc07a86c323ee0f9c2cf84630d0a395c486881b02d605c43b086c923fa416c20a863f2e564024a1546c986a212449698d3a8d0b1a4434286c3913e168233bc6770d2240c42d08695241a0a1c8ba8061059a42441fb868512d91a5616785a18d2a168435cd42f24111a5616a869524111a9e09a82f88d3b0a7c8e446978bd2451a34ac26b0b410a5608a869500aa0a549a246959c4a533c2d0d091024a451c90685a12b0e47dc44c86850d2301ac904468582ee04249044677ab0e47da2d0d7250f76226c3df87830f6e41b42d0803f2402078c05085f72a863c24a2e90370c4e5de411a81a70c76074c3d3927e8af30a5c8e445338a6615e2338d58508bd19bea99857e8cd315b417c45cf845a13620a9cd1b02a50b0602b82c086d717841da836a8423377467d8211184e0e4c00f9245265d08466ee83b1265d07e605d80f303f2067c10844558482038c22a4331a72a109c2e7939e843f1d2412083e1102a21243c7863b2e5a239c93c95c72ace02fc30c88d083e7038c0f9821f0fc20cc445845a9938616a2208c07d0821198e03e96628c6f40fc914842f2425127e2d782a688bf117c18ac27902320c7c18a912488ab1154b9f4293832200c61b9958b081213bc01888ab033a05645af4031852613c425484ab08d218dc455933d000e)) (q (ReplayFast.packedGroup 6 0x2e42d680c88173170c03884f100b2014419e8675003e1d5c38a80030d761b1427585870b021f8c16882bb030a174495f809d00b612140df822d069e136204ec169080901c62548051067a19d41ef86c50b0e1b84038809d0a964fe204ec945030901c61ef8a2305ae014419e86c50d7615b416c85870dc2170c33a801f0d5206144a282812a12027411284070c6e01c204ec4f70955016619e8051003e05042e184f105ae0a4c91e86a906e613bc0c28b5f00b21c0c37086df0dba566c0c381910bde0b6458e822500e2023404e855280e3157c825405980a20cf400f814106e606142e184f105ae48f43ab871500064cf4ad8405191560b2c33a833d0b8619cc3ab86bb058a014438a85d10305014616587570b8619d433986bb058a1b1402c833d003e1cd437086df00a202e4038812314fe06fc0a1c6371a75048e39a87570dc21b1433a82cb0b8619cc35d82c5003e0cf402c86df00a202e4038857f0c0234ec166921a81731b1435d8895098e15fc16682870692180490d8d3a80a31bfc370873505961d5c2e186750ce61aec16286c500b2014419e84f1263a27e4277838b2806244c166828705720e6c09180b9083e12a205cc4231466124405c405980a2007c0a14051859619cc33a86bb00a20fec1c180c880a31d5c2e186750ce6005c00c805900aa014435d82c50b6e0cf400f86a90e2a1b7c26385190aee077c4ed88b725f60aac8fc91f48aef170c02c86730eae1c5400b80510cea121489b8491050e0e6a04ec64b013a302a19ec5fb003e34842f685870dba1b7c37086bb07f6102436285c30cea1d5c19e84f109d6128423a9607051e52e44ed88950cde15dc2e7433d8532007c69085ed0b0e1b7c3708a230d8a170c3ab833d09de500c147940b1226117c325809d181619a219ec5fb0bda19d435d833d14460feca6285c30ce61d5c9c9828f073517ee2f68a230d760feca6285c30ce619d43ab84a909d60a3c9e4839a8bdb102436294c50d76170c3398675003e0e0c06490070746000c2f68141293a11d414c84a909d60a3ca99866f06924c3c5bf86311a7619644db875308aa5ce462c45ed8cea19cc1c18d348b871c042d684a90a5a1292042c0852a6913465ca843597262a445a78931126a2e143a882e98f1a156204ec01f265e53b499d887525961344174932f003e53b499d88752596134404e94d9048a153c5f38ced17e61b7c1d186730cea0b5c3ab87150a4e10d2268c35115520d4c5fe869b273e5a8413897652d3910d621a858685d34cbc00f809d29b24cec43a886b26720ba436586df26d23352174c01f265e0274a6c82e926724cec43d925d0746153c16b87570e2a13440e78c6319a216b61ef858689a34ce4174933b10f2216c997875509a2190c25780c319aa149c60342e9954e4ce4569409da9da0d4499786730cea007c3aa854f0eae1a6417486ad070613bc83389b50c6216b404e830885d34cec43d925d29da0d44997801f0a9e419c1748aa709de093459c86010bca41a40b380dd072d0ba63aa933915a613bc1748b608b5b2ce499c8b608b27091c7189712853b1cd414e458394de2c122bcca1b0ba915b633a85ec8abb000c92d4549833215722a1c5af0af1001e1e2800683771b042e140b1816206ea29ac07d1a9d14c603e8542893f01f45234453843a1522145c5d30515111e11d8e3a887b1bfc6ad443b810a38fa20cc23908a50fbe15e8530853b1ccc14e41db8456076a1decdef1c410e0621d9458866b38c4255837300fa14cc33d43338a6612aa185c16929f10bc61e88333066a17ea174c12f06110b5e255863300a50afe1f78381077a10f2029c0530cf5060e167849e80a7032436086bb0bfe5e8425085af00a60b3c0c2928312ee0afc06485ad03060e0c16992ed298a1aa4167956105a6014c31b92452095060e360818281835b8c06041bf87ca110a0afc0d50a2229741178519062252b2064c4a90ac6129431982e88157057c11840718d46006401382811309014ea1780ab0cba12ac16980532886164c17882bf25da14d430d40538cba02ac036807100a60bc2055c65d1af612ac0498193012a1974be1867703120b4c223828f281613bc15f8197054602ac49380c9037e14e430d82290ad902ae2d685830cce106416b838301550b5e112889d2c9a0b5c18545838b060ba233bc67b0cbb18cc2554643918e0834a2a463194e620b41af835515d1175607a913e8aa7562c7f781768a7709840c2409d9492283c2e295d317f2154c3aa887b265e53b404e925d0636073c8ef87748a6b283c2e295d317f24cec43d932f29da497418d877502ea0812231c0d9049907d61e880e303e911462048484879314ec5948534847f08fc1e49139063645121e4c31f063a471a11fd101217e08fc08c43aba3760eac25c949508c60c5c88043aba0f2415c18b9060840f1d6439587150dba0eac8a592b32e821cac3ac87150dba0eac22b801724ea503c0139585282e1144959801d20ce423c1039275211e33c417c9417200e1fe41628e2f298a0a1c32183c90ba90eaea7c940f003a19743188207a81e00741d58207003a503c1d58cf12b361d6427882f504b251ca32ed40f003a19741558cf107561a9a32ed40f003a18c6833920a87570aac67883ab1ad110d61c184a48843415410343bd84822ac21cdd0070ba9) (q (ReplayFast.packedGroup 6 0x24415d9185009623c48e8404b8c12475c2fc91d50096045c89986d704a20fb4acf87b70f6a197c939919e822f16f411340918c12475c11a907f23aa0b64147916f0b7a46fc899803f00961d8c0a08091022e04440c6919f23a211e4189865f1456473a11ac0a708fe474a035c0a100d641fc17591d280d7028402080c723a601ac899803f0c12475408c8235057646fc16387bf0f060ee422d846b1e12473a11ac55b226600fc8c284ab08d60f0c05d91d7239e4204a2e87c31df5089e147916e80eb01d48e740c785320102050c4090083408402088eb203101d6230960e80bb128404e404180824094029870f20410106810807500ba0fdc02080c708e64d9a03ac61307ee02846b3807481430174239901d08ba01d602e83f700ea031c11a404187ee09a480e8fcd0082184c6b3805d0b3e0f9c2ad8227082a1e1478481c501421bbc50f8f6481435314811901f0bee028429c81c109fa566cbbc900b20da49c412b865f112e1ec42ed903684d30fdc134846b295e53141f2822787ee184c6b38e37050e0fdc113405d87ee0172113c29b0505017608c82270232408480c80c708ba407402e84cb203d031e80c80c7203e132c1358118818f09aca6282832032167c08c80c72eb6208c3e082871fe24774168800485070a9c16682a7057209a2113cfcd203201042cf86131ace132c80f9021298a1994063840110361d84836828309aa137480d92a31ffe089c1438ff08507130419684fd2c1e4072063c3e50ab6031a134cfcd2032167c3098d672006531413484cb203e40842ad82830c160f94063c4dd09e623a406385868507132c80f8665204201042cf8823103e1e143e085f31206001409a97631cb63fc2134d0191f9a53142cf86131ace0a0c40d860b07ca09a481087d70212156c20a901c85074a94134c11920063f3404f93f506ee566c80594d5000a0b2c11acff1030a089e7e6901911325c943db906d05220f94a938ffd2a8e407210ac15b013a06720d0d2792ae61e04715409d832a08542ad93510a62068413384f1094a092c718867b044e08b424a809c844f150c06a42158ab64d4429881a104ce13c40c98215044e530c33d85370e2218bc0bb9461061a08ba113c50d09e213b42c742159c62092c0c984f10a62156c0d0935104ce08542528487298619ec29b86e50a86089a10ac2150139089e341828328ca0d6c0618be4834313c427681a10d0634046788d072c12315a0d0ce31032613b427885630a1a06841348235044e530c1c2968f0ad1089e9a88c070b1e089a11ac2ab0a1a4d4428b8235084e151c7a54269834214342ad819309da0cc49a894c50c6d08d607b83b1044f53140bb41e585220b4c15d82cb044d077e187822e834313c42768b0c825f035413340f781ee363c6bf812f1b2a320cb048d92830714941ce41558cf604be6bf84ab09e2320c57e80f71b1e042c0a7812e81ef12ac2758d7f01ee1a9457e8d9502aa53c41388c8301c61f646c940f79afe34f425580f703aa053457e8c83025f038c223813300e103de57e8c8301c634f42558d7f055613b4085814d025e111a067d105086e038c0d281a103c903260288d2680e303dc0648cef19be2b5467581870c760394243807124fe22b43c788490bca571c5b184ed11a501c66758cdf0bc21a0c07b818715aa033c072818300e22d8a0c1cceb19be178434184f101ef033c5f480c919de33ac3a28cdf15aa08d40c3863b01ca33a4af889b9085a570a064ccdf019e2fa40c38ceb00a21a0c2f080c92d9233a2064cad501ee337c0288683030e33ac3a585e10176077c24380c901ca05a42968485086216d207bccdf030e33ac134829300a21a0c07b84ed030503de66f8ad5052601443418ceb0bc2077c134852d019e061c2438b632ba6050404480f70eca444c7f58ce519761a8415295551d090a4e66f826915aa061c677829316c603dc30f84eb19c90a4eb9e826995aa33ac0c380e519d21d44a2a41dfa532061a0c1d63f19c9033e0678b630306077c67284eb0be1077e0678b63030e2b5417d8cde830f338c1418ceb19be01440ef80cf030e2b540678be900a233bc67584a104d233820efcad519be01445b1829303be314c071807189d601c20efc05319de337c6758249094233840ef861d07f214940db97c924450a4e5b1818395aa337c6748089030633aa141cce319be1a0c6758ad518a6038c31e9745035e22b45b1878f019e2fa411a946d01f633a406184a119c1033e71880ce83bf338456a8ceb19de077c5f48269a8ae314a0efcce119d6339c67786d115aa077c2808c5283bf33846758cef15aa04e45b18c5301c610e4456878f0bca337a0dfc07d048e06740ac81570c09033e0df807f019e12aa0dfcceb19d22b540c1c9b901c6314a067c33519d2060c03e824729ba06740ae80cf0ab2164c2088875072614a4b60418798a62fa46748ad519de511c43d88a124ba21d43ff92cb0ea253744e089c50c7a038c0e892e52e8a0b942f2807f0d0609c45b1940b06e632ec28f82cb0f1a332c11481a504d252220c1c74d0e8e1a0c0288cee8287156c31b41238322297a05cc72502f50276164876c80e305ac67295d3029e111a028d4c500a101663a9834080a319d405c82c30b8601c4278805900a20cf436284eb013a500c2bf818505060a045af81428173) (ReplayFast.packedGroup 6 0x5214250801d05b202ec06880d700ea01dc0ca833f20ce4ef4689407784ea014452f88c1273e03542bf4075804205a4319803b0e5601bc16c80d701a209d405d8759200e13b450b94c50aca1c543659417290a1284028801d00ea0d4452f8273118228ccae7939f132201dc22f8c1c80ef4c3c28c80a9295901d603a807700f6367c60d8da5191e36acb7f884326d101ee9178a012d0901de3a98077245e1adc4d58507154901de03b8af715de0db48e34077a862389a03ac0750b7201dc70a8d7918922ccc65980eb034a0e9c9ad4077aa22545440a86890f1e32a49f48b2680eb32346d18b071b3a36cc07196ff081e1a243e840218076159431994170eb21caca4284a100a2007427c807501a2035c166816100ee046c274811f0a1652440c2802108da517a03bcffd023613a203ac1690c6600ec395806f03960b62037c3cd057a121201dc2d300760a34028803b00de000c246406f8eb200ec0cd84ed04960bd4a62806f09420b44a7c807700ea0a5c02d4077892e55341c240758942066c2768d1b02862c3445b8495121629d4227406f807613b41b696f7037d00ee3ac803b00de13c4276807700ea1284b7b838500ef000c9944075803a01d4037824b0eb2027418584ed09e20e140c48283053212941d1849b09260b6c45b857f0a22519465e83570ea6115203ac06f013a0c2c3ac84ed049613c403a931d13f206740ab87030006531416d894102be19ba037c05100de00ec76c92f480df00741d18573087e04fc1ed88131142050408c844300a22fe4ba280c080c70074134403b861600ec028893300ee1d6438185d1003a018c078806f00f60f94221824b2bd103c601d87590e0656c2060d5d50d0501de3ac87030ba2007491e828480c71d6438185d100760a1401d807700de01442b2819d25e900ee01d816702b6017602884f8807700ec001834a80771a94351869b04e20e8c00e827f0586169c2d8803b00ba018c060813f104e1514071863d11621f7c965878f101a03f49c1807f2ba6109c52e8ba680c7017412588c080bb1a6c352827f058616c42d9803b0b4e165c1a28271074600740a089e50bc601740b5824b0326027419880f1024626f422d848500660aec218806304e21bbc0f281ec80c7077c01b82a5058a5d240318c29155a23b460941df83be1c62162c0372e920a9403195671b02552c64042a59ff60c3c2f4900e80c70a948ab83e900c616ec43788d1121a1ddc1b0914f22aa448ca7b84b11b050a9618785e90f0246ba01dc2c30b6616c42d3859704fe1a941d182c5003a1bbc0a085e302d6092c0c9805d013a0cc407889bd0082116c1f282bb007601ac152840122661e048e642c58d36007408c828f1aae03042b9843f0a822fe2161c69b0d3e19f2152c823103e1f0444d82a5280247bcadd913c854b34c48c442938d6e2d12089c01d0556153407b8f032482042c1fe865302320a4c168881102261e7496a83071a010a4ea8897091c010a0e3fe929a84d7099c1b84269813a050212bc4a101ed07ce31e80e307a20bc40f9425180fe012c1fb82a300d508d648d9416837f1c2c1c2410f866a043a0bfc24126fe0f6a0a3c1bf1bc2051c5d4817f09e2379a0bfccff1b1a2c5c0df8de1028e2ea427689631ba9051e0a382351b19051e0a38b17006e36343a98226828f363401b8c9b0c7a2c5c282880d259622c440887f328b61d4c1e8823b14a629440bd936b0b3216f42fc817f0d5200240a3941a82ff33fc58b80370ea614144088de70c9a353464d863d101a4b2c458827114a629440bf8dd52c960b9cb1c88b50fde04cc35a8173064506fe6c681bf1752094411ac35f19fd06fe12b823509de375458b803704860e4c6b68ced1bb606dc96e8881102e153c6c695ed255a0e8c1a8849f037e02ec03f926084af363482a932e846b08d406a8251a9da363211ac329162e00dc6f3964f10f6228492e88752596090c64d80e305ca5fe42ca80fd00c2535c01a87c90ef63634a70808e844f08f41f188110f3a26ec9be402582660d7c0124215873e18ec21897df03cd073e694861d1a49072e028852d0eb209620c6d2ed0cf904e624a964c824701f409140ab921602aa09bc94922f645f208bc7f902a60144bb84107a3323fea082c5d52286132c17c40e181c203f2063c24101f203ec9f4808901ca2d52062cb930272305a048cb4f02722f5203ac24b042901ae8ea913b23de2264842406983d216a2033c1cf0f2e1e0c7e9813680cb41fc51a83f72216116c1dc8266809700fc1518040807f028402080c70c12475c89986d704a201ac0e2823520fe00fc0258119039e072c8df82bb230a027c032919f020a0c5c9a987b70f7e1eec8368783113601d48e790812a86517492180670aea01a47b04075a3a60bcc8e683e90ed601a411340658142031c89980410c12475c03581c5046a41fc03291d1009604640e791bf057646142fc807525f20ddc9334075a3a2474c3ea92a524e21edc9a98317233e5b9cab684fd00e901960508041018e44cc36b860923ae01ac0e2823520fe012c08c81cf038e072c8ea810700c9019e04f87b70f7e4a9483687832bfa5174062863f067222c2032c3ed237e0aec8c285f9226600fc1288f49051e567c8b780110f6e16f43da926f0cb6019403384b28097028402080c700d607148e9823520fe))))) (q (q (q (ReplayFast.packedGroup 6 0xea4628839316960d64627869b07aa058c30280ad07461a6c1a883d502c618140da86e905720acc519801b221e0d341bd828f04b6016c20184aa8017002c5e8800180ee18f4005802f05ae01c412294ed265e55dc96e83a310ea4b2c0008aa7014e0b8415480a900a22b9cbe383a915b22b4c06c80ad87325fca054c02f00e209140548076814f175c1d1802f00e2091403b863d04e2028c05380a981521a0a053c3a306a200bc038824500ee18f40288ae72f8e0ea456c8ad301b20e4c3189809015a443a051c35103660a9cb718631059a0302000d2dd10ea4b2c43e88810c7a4d94abb875113d2074497288b1006a0eec1be837f03ea00040f981710d560d9c93494d68017002c34180a3005e08e403b92dd038a01c499793bb074601449b089f113da1e3451340a380161a0c028802f18ca4eec038400b814e00bc03b823925ba21f443a92cb10f6228405184ab08b602bc03893bb2672002c55c975d0bc23152005c7510c7a24ac95785dd0d5600042fa8627112e4a9493580b30562002c073961d05c902ce17182e101d209f2057c5d90c7255e2053c0a700e102a6a368ad6814f53b401740a3805e01c41ad94ec80ef01dc038407b8186515203bc07716de00bc3aa8ae300f634b49dd8bf7265e091c03e83690a6a5efc4aa80bb01ba515203dc07b00ee2dbc017875515c6090c16b932f07464cec43a887b11024b2c92e881707c60d44288838b18c2038c9f48775017601fc086969f0146086c112931d298a02cc5768271060a0b62051cae318c2038ca4393110dd20aa41598101056a0b7c1378271030901ee03b8b6f005e4cbc0288d2d076a0da41c98bf680ef00bc3aa8ae318c2038c9778036805f01ec1a8802f16da01dc05380ae80ef33e45708071048234943a983e11026228403b805101521a0a03bc07115c2090469280771a0a128c694407780f60d4403b80a28183602473982a7016f37bc88740098c7a09043a983e112762404406859900121eba03bc077015f1a0c03d80af276102cea7882a70e5a1ce40a940af95c2317c0718d2500f60d4467c87d904e2577a03bcae11a4a029c03882410ea60f8467c97391a1e203c445807b06a2014469484ef1a2e51dc68f844518be18f422a80770a264cf2053c051219e0e4c8fd409d9162018404f8035019d01ee04e8d2515c201c43a9807b26f9027667c809d1a4a2b840448b6d06e6029c341409d9a4a2b8404e804118be18f403882410a0a05ec40685d7259622c413882a7059622ac67c802f135610bc5b68683237e06cc02890ce814f01c428280af1025027605980a7013a345a059ccf91a4a1a0cb0188b9015f2284054d74518bd029e27780a3805e2db204ec07f0096135427a84f303260464265809d055e171c661409d9a4a2b8443488170a0a01c2017cae119f201c46928753013a330c03d802e813b317c5708cf91a4a01c4044816b0c7a2764138936c80ef330c011807680f7038c62f40778d2613543a2807b00ee335a03dc0710e8a2b84bd48a8107460aa4b9f93eb18bd01de10c880d15c22374038406380e21d4cb1580e30c7a018c03a807725b64bbc0e78d0480ef01c411d807719f233c4be38051028d01d6031823b01c618f4010805300e21d4c03a807719fe33c4a2b8f792e8e4dac1ff8beb01760e8c92283511a7609c41249343099237bc73940778bca4ac46be407580e21d4c01080630d52038c31e92db01121794017937d13b21e1c92e835104e24b2c40984eb25ca5cfc1d1807507ea32fc78385cc80eb18740518d1c80c7042c071863d00e20144120805316e60de47bc97c728ae5d1c05d8b6d16720e8c7e8824909924d0c15c83bc80bb12ac01080530c7a1a0c3a580630c9e22b445188af0f1e4b2c40b807125ca24b4b87973f00ba4fa4154865304f60e8c1028fd101761324037c249077a4d0a031c379035e4b6a02ec50f048238c4545403b89361912013c2db098a54cc229822508ea0dec1eb401d8e1e0072010c55b003b1d6400e803b00a20084031872b0e2a503c36d805d054219f447285b1004e3c0c183829f00de092c1038a150c6d01be031803b0eb21c54013805104b21b6c33e85b100de007402e872b282e059405d835100ea032c40086831896283c5fc874b01c6389c038407580a2009c0108112804f00ec03180510eb21c5436d867d0b620964037805d0542503c3958021003a10f416c8027016e02cc0579225116e0aac987829f1216486c19d85e923f101be17a805d803a017427681410eb20174276803b00c6503c010801d00de1c5436d805104b219f421e82d90b6202dc72885a280df1d6402e84ed0076018ca0794170e560084028801d1e064f340b29585022641a44ce405d80420174031830b003a01bc781803b0e56503ca62824b00a223941038a15014e18da037c02100ba018c3ac803b0e2a1b74a07900700a201bc12c82d880df129412585ef27f205640c4854b05722d7a031c62f00c6014433e406380ea008401d939d0b5e01443ac801d0db6537c330866700c628b403b84f91d0a01ba03bc54300df129424385af00a20b54167806f04d6117c1ab94650a22061c244868280eb0084252862f0dbe01d42499691070501d6317862b040101be2d7812f0c59008601d8633039605a4319803b0e5601bc3ac9007004213b450b8565282e) (ReplayFast.packedGroup 6 0x40348a8700ba2a8c1db8071153a2a7c544863d09fa23bc4798a91027e35149e78901102a203430c861d0c2a212496587ff021614842508a9701d65014a038431014a4e1c9ff8a8f05da522a038c05d154601a454393bb152101760108a9d00a20172034c07100a22a8c034809880e301a454e805d80ba2a82034c021154601a4275861e80d301c454f861d0216036454c809d151e021454884a115262a5c207863b014e2a6c69580750ece10c4245884b102e01a400d9568814f0c0445f4071813a2a3c3698085153e1d1437a88cb114201c469b8a9680e31284038810a813b021454f8a890c7a0264a3e810b013a4b8c54d409d836a0efc374852507de557a04cc08515224cbc54e4085952201de1d9800080eb1d9c292809880e32a4c1fc8a91153e1d1430e807110ba216c41e88c908ca1bec37986f908620e8c54d97a9151d01c654c8a9307f22a4454f861d099a134c25684af024a2a6c038883d11961bec1d183b52f722a1a038ca9307f22a4454f861d0dde595423280bb08621d9c9dc8a87156e4f3c544406386c223ea02ec6a90a9e13ea015d60d0d5219ec11c87a310ee1e949738b950472153c5c283c10869000603880a70002008403b805d00c6021471884a100562da4b9c947d1fa100ae031800100561a0c04284eb094201d402e80a7013a0ea405682fb28fa334a056c00128fa334204ec0630002029c03b805d0ea6022425080ae810b017403b8753014e02140568089013a02beb9c973f102a1e3c270409d815a021403a805d00561a0c053807700020ed45f782fb09d60272056c00100561a0c278808500ba01dc053800100422da41029738810b02cc031407580c6000401080750942345203ac0a700561a0c02e8001004213c45b982fb09d63472031c00100561a0c03b802100c613c403a8c6480c700ac341807700020084053808500c6029c62b8cdb17a1021603b802b0d060004718808500eb029c03a8000810b00040158683049238c402e80770ea6029c1208b4b18ae128c0b792a107460ea41a88c4f03c2314434d8163015d01760158683014e01dc0008021010a01740598cf280bb0174000802100561a0c03b8753014e090431d80e5015a194445688af0f1e205c62a80fb2e7e01d405d83a30a7e4152056c05d16ca27244e58001004233fc015868300ee1d4c05380812e7e4154922947d010b018c62a408181ca18ec3a982410796205440688130f1e21244509279091e34dc04085bb0c321854a0d85e70d9a22340f387610d1a105a02ec00111b600ae053807704820004010805d010a00ac4e48cf30c760394056816b1c622fac82a8d4519b6559c4738d13102a02fc05e878f1016212493c9397091e21bc0d58776815b029c02e802b19e601dc31d89c913960214354875304820f2c5d38b650a0a237c0bd8e2b26d620342ee85d90c2a12fc77f9297300a0bdc441402b80ba1aa4053807700020084b1280ad16d200acb9c963f06a24bd41d182051fa22dac98b8167049258e43368773122102b60008e3100ee021405385e100ba0904276809d2c7e2fbc1da890118b102760538d0d0a462fc2042c05d014e01dc0008021028e3454b12963f16e613b468e405d8d52029c03b8001004201740a396250bc22dcc7188bfb010a0cac20984a11a150216000802100ba01dc05381470bc209044808c6480bb01dc3a980a700ba5cfc4088813116a228404285e12e161c94357408580ee029c00080851c622fac66d84a119e102165b2963316ca27244e580770ea6029c02e973f1026228440687ff259620543c78085199a1b4c62a863d0b2a529421c87752752080c45882190bba1854040809d070d02165b28077014e01741bb8c550ea65cfc40988a1101a4b2c40a878f294a10e43ba93a9010a4b9202ec6a9014e01dc120800100420ed402e8beb248a38c4a3e8ba725b64f8462a405d876a1aa4053807700020084b1285e100ba38c41958595114e22d4276894d17e101761da80a700ee00040108b391fa251f402e8b4a80ef02b403b40b389420002056c00109e200040108d2d015a2fdc1da80a7006e2dbc044874904820d9463040ad814e00dc5b78089000200846968749049202b41a88b7f0d3631840b1877524ba204cb9f83a306d20784057c3d50c0a28cc00d97be815b00dc0008b6f014e02240108d2d0e92089a053c00100e2029c11e8ae300422b9c0568ad90c3a02bc9b0849c815f2b8c000802115ce02b456c861d00ee01c4053823d0492128c1d183a909d62ae45698add0c7a06d40c18d7d15ae2b7c45388ad07f212bc42d883f08ce133c05d812507924c0a056c0ad015e0004038802115ce0ea4a3e8ad2815f2b8c000807709422b6c31d8ad709d62b7420780a7029e116c038823d00422b9c3a283e110222054406886310921ffc3c484db09ae5bfc245820d28fa1c7c257887f07122b4a056c45b000201c4053823d02d62b8c0108ae70e8a2a9c9b083e1102a1ea45078141089a129cab582f9093a068c56f8d030a420b2c85f40a980423a9a053c077000213c45454077800200be010867a801703643314001800201dc0178071048a4b7444088170016029c3418ab92bc214141d18351104e06cc12f810c814f029c0008ab8814f002c028802f00ee01c412292dd1102205c00082d72bc214141d1835118ca)) (q (ReplayFast.packedGroup 6 0x336c63983b500f631f405580ff18f1018e63d807b18fa2af40108c7900c631ba03dc0dd00a231fc03d800081c3084c079817881bf05d4093813101fa03e407080de81bb008463f810f17a60374000410f98de31ec55e83b519b631cc07fcc712e72128463a40dd81ba01ec0288c7e81bb31bc0108e3118fe2d341d989ad09d631da03dcc79051231ba039c067196d01ae028802b8116323c0158be12bc20ec4000402b991e022c659802900fa53b41a8806b06ad00a641380010052022c121802b0e9a32344c5898f169e586c0d6887918ce1e740398bd50c2e08cc0be93f30426052c80684190bba01ec42c843b104622a2039c09b051a2d3c0009683190e01ccb25402b991e00a6015802917c22d6c4f78000805700ac014c02929d900ae0a88b3700560002055c08b00ce324465a806380c60002035c06b01550366000812d06c6034e003811881172b34000832f157d019e0338acd00022afc045881908662052045c245157d019e0338c8f05120002033c06701162d640a88c8c8117019c121854f104e15c41f9406780ce090c03e808b066a01ac9aa8881102e02ac06983572a21034e0558c670aaa0002055c07d048e056c6a397348117323419a807d048e090c0458c6b02b65cd403f8d4701ba26fa045c2430d160d6caff406b81ba27e403f89b880cf019c5f08bdf17aa0f2c121874727ce53b499786212eba21d435586f10c8e079a033c06727763232033d3bb191e090c00083b704221c84a368c8080af523c644405587525ce201dc3b50901006e30e8146802300dc57d8c811daa361a003c011003600ec0a0800709ea139453e804f893212a201dc03b00fa48f400380cf0b96174c2e4804f0932108a027c4f3083612a201dc07d247a001caf2801b000e24bc03e923d03760a7425a401bab16001c00882d7016612a4255849901b205040c88b1c8023008400380670cf5001e00d8299052e004402a8141000e013c0888a7d0a1206ec799803b022d015600d804f0222004402a89e705960b340a0949304925fa2027c0112b22006e0088141009e0f14753804f077e07740f483c5002204f4169934d05a204940c294c50cf63cccacd891513861aa435d828521ce006c02b804104ce0f94035404f9e2a00440008125298a14240a089c32a2e026c33d8f3300a61aa435d8893030a0a1404580ff06860b040d8801b009e0b64020806b04ce42040f584788117049487380d30036015c16c941100820f94927806b08b64e2a035c06b011644d44e39132814b01cc13b408d959e0ecc55f401980320b5a045d16300d617a436391cc809f0234aa980aa8023562c008808b014a13c416b84ef032a0a1c03e923d0bc61aec02889e51e660a1499e80ff2b36013c1c6892f2d2a03a429e8dc50592099a074c2d703821254b3340a5832a022c03e923d013a19ec47284f3050a3a14052935e802300040ca819301160a44074811500fa37bc920808d0e321b9415d95ad2b0a256451d8377002103a61f2822f01560b2c18681768117064c0ca94c5054e01f40c8808b15d9035e2cc890c819f1264b4940ab83be0f9200ec2d7003a4602033c4eb00421434799842680cb005ca62802f0132164c15384f300ca1c642bc84e32c264c3c17e875d0a724aa46268c0f156e4c34606406589da05ac00b94c501560b5c8b182a7007209943db87bf20da033c0328a6b14ba549c87e961f22023e5c829406582d6005c27694c5007202ac16b916304ca1efc15380cf01ae1edc83684ab08b612a4243806500ce11bc90b94f3057a4642033c11b2436291481a406585ae458c13287b720da1efc255845b1f2e11ac03280672a8a587c8f94065a2c609943dd889b0f7a1fec22d8065144a044c84c9097148a17dc921836b0c4d035e255845b008a440c033909d1f2e4882067c4ab08b6033c21780450a323e5c23580d700ce132c85440d785ae29ac886856120b1033e16b800501ae29ac52e95271fd6033c7cb85611f8d035e255845b00ce132c8218f971fa902ae27684ab02ba159c1538017011a19ec271961305fa046c06b9273047d00660108052802f00bcac594f908d223ac087812f298a13cc0ae800109e64a5400c8017115616c4475856f11ca19f42d0842b0cce076c849831504f202ac0e1818d055203a409a90d9062642fa074c13f0bc203a4501413f988653b460c412fa9f2562c45580f505f211dc00083170b6251848d440b9a8c6026201fc0b903f5003e0e282d702d6091c03e8335095647bc06c97bf210a164c08c807f053200fc89d84cb001e47a49338a6882474a54a7c85630042128420183d2823f0204ab9411b85ae02ca089d09f08ee42ba005c5290015040e60c81d117a903ee6da81d1192101a63a2861d00d103c6a8c8abe80bf03cc104816d0206017a06fc0df0d6503ae11d82632f3d03a65f080e7956a25ec4bc93e51891029601084ab0a4e0292068c045085e22ac8df40cf9fd210bc88640cb95564cbc55840b38952097425540af805e13ea056c4a11945029e18e82f8809b000409e84752b0a0132052c085270d0276010973c8133117c00040858c6a12a203ac07506220c748954075a1b20c3c85f4071aabe4fdc23e823e80d3278c45688cd270101760348a8700ba2a6c0d38a9f152204fc3a9807100422a8c3688919000101c60388a9c80bb) (q (ReplayFast.packedGroup 6 0x2c00f80511921007e007800b00261bbc05583bf17aa000409a800f001632343a88abf00261bbc05583bf17aa0e8c998820f033e5494644944710ee222c43c885b10ea0004883871f2cba12b4bd682151909004e00f800f0026002c05d86ef0156019c000802b169e0e4c5ea8135258d00ae000800b01761bbc0558067068e2f5401580298d360dbc0b183d50c09007e00780130dde02ac03382d7003e00a434d836f02c600ec003910f30120dec1478287248e0b64a4c94248077002c0008b4f0af62f52014c00f0026000400f800b169e00a4633402b8016319c000802986aa0534ac7401f801e004c03386ef00160dcc055810d17aa007c0058c8d0dde00041db947b00ae0554bd5928f08d6008a00fc013001e002c0338373021a2f54646944710f6228443b888b10f2216ca058001051e0edc8838135000a15440898c808027002c648800f00a2002c0158abf191a5d742f08c80801f322c005c00b001e007c0098aa517c258945eb40138052116c0098021001e002c02a803b136226cc65b8c9928fa037c031403b80aa004c014852f08b6092401d8021003e002c007917901c25ffc40a88490f1e20443f7823d00020f2cb128c9b00f6239cb96937524f2186401f40558016003c8bc80e100aa5ffa014c00b001e45e407097ff0052015656686b7158100a60098021001e002c0358055005101ae0058c9f2c4a324a02ac03b001e038411e84a2807f078ca6d83268077004c010800b001e00041d9808d005332dcb128c9a8027007c005800f22f20384bff88110f3a05ac009800100d62f745278029102200fc02a800b001e05ac03b803b051a029203bc00b001e05ac00980e100d626944d487ef22f208f400083cb1342140c23887250d0e177409587b72b760cda02ac00b001e05ac009806b116a1fbc000809b19620e84653906905ce04cc2e0403f8016003c0b5801301c201ac00087530c9a31a2014c3a50766018c0fc803a803f002c014800f02d6004c00081c5003e01aa014c0010762002c007917901c25ffc0108029159a26c44d98cb719b6327c2508ca32e72047a014c021001e0004096800b22f20384bff88110f3a00a456796fd193500a6b19800f801e0154010832b00ee00fc11b8028807f00040708aa5084a2f5a014c00f00aa0084195800100ee00a401f8ca100422b3c07084a1194a5ce40a3403f80422b3c070875306c20f744f1881480530384007805500420cac0008077049e00a45618425192500a6070875306c20f7440988a1094200a45629253158100a6070875306c20f7425088150f1e20443f7880d079610944c98995192a5cb493c81a1005200fa03bc021001603845668be1196e336c64f821f01590156005805500d732bc015807280ab000400580e106c2015447d808a80ab0004007801f803e325a01fc0bd017e017c1934029841a0d84282880f111620443f783b10ea6183c01f8e270c2a18642ec81c725fa0c9c3668588803f0d840708753003e59ec40a887d267626ac564401f8fb62f72007c0010016038400f8e31005200ec2f5806b06c201542f0800e80d701ac65740559c6200041b083ce807701cc65840299c62000400580e100ce32bc5648425192d007e000800b01c201745ad842516a1004e01480728017038400582450026007c055839300764b74440881700020ecca3a95e100b900ee009800b003e02ac1c98b5d01f253b2009c00b00a20374005805106565782005c013038a03840888077021e1aa40058c971926264c4ca8e3128fa12845a88063018e5d2446e808105ba204a005c013038a03840888077021e00ec4d489a500162d5c02a80f281bf071407088dd00ab20543c788110f3a090407580df02dd002e0098077193a044408780510726002c65591fb097900ee009811100ee043c0708e3100760754250947d16aa0154031403b81c204443a9808901fd004e070811100ee01440008be3002600ec1558bd72e7212845ed403b80260384088824100a200045f1938310262284407888b102a21243c787a91022216c03b810f0ea604d4884803b0df61b3c366818103a6186405e820d0e42154407e81131926264c4ca93ff00f5044e21784d280270384088824100a200045f1938310262284407888b102a1e3c3d4810f0ea626a44d28c9717ba04d488486fb0d9e1b342a892bb0252074c30c85db017a02fc10687b301fa020c009411180022b2408784f100ba08f41af947510221e742758ac702664b5203bc10f02222b24070861d02262a94718805d047a01dc24e41138c3a08dc3014111821e038412080770945043e0288cb100a2051c56784f116ba0224070875301ff089c07cc35f000103cea3a800081bb037456740e18002038465a8021195a01441978cb281c31bbc33d86c501c22d64000813306be034a070c6ef01e601cc6568e3101c22f7a079c4f10dde03cc5ef93bb195903ce1c98e31015632b2070ccb31a8a203c44583b51596090497e871f13420002063c06311ba20543c788110f3a12845ed84a11336267c64a824108b607147188b55018e17940b780df01c102ae03180ab192203cc1d2800081e702ac9978c9081bb4eec55240ab80c643ec0004073815601ca03dc4a11929018e03d8c7d00c602ac63c80dd17a638c45a68abd18de589463840dd957a31ec0318c7f18de) (ReplayFast.packedGroup 6 0x4eb409184f4803f0a341508001009e007c03080550002000c130802b000e424a015c0010056018c023845b02e617a401f406380ce0002015c003085e3c54015406185a2007e027828d05420004030801f00ab001c02a401f800e007a01fc001000600fc189916a803f0004001802b1e1a07dc00f406185420a3402780070b5e0004001800d00d6018403680691132018a036c003001a16aa035c5af04c200040018f1700d201ac0b990d1075617a2035c003293648ec2f440699e2e000403480a90b5e02ca034c003001a0512033c173003f000c00f831f0559007e001801e80c73f1c18b8fca80c3000c00681d6809f0a3415080010006001c3628ea7004209dc0278f0d002e00040038055000609840b988eb21960c7c717405580060034002831f06263f7a027c0330076162c3308ea70042063c01ec6c52e3e5c6a001c667000600ee0649498803b00842554003803a0a8414680010b5e000c003803d0d8a3a9c02a96bf14da4a9c2ae82bd06ea242c01d831f009e17a409c8a66809f0034027403b8b5e00340028045007e00ec84681730bd2246c09b4055803a3a9c010836d22b5013e864910302e63f9201fc00d027500f6003801d05420004001800d04c240ec01e866703320db404e804f1de500f600e86c5015d00760038003298a003400080690082046418f91bf008a10bc1308d650266132c22d801d0f02471411f91c31d22470201dc51d05f1000e00380031d4e0b4401f8001000656b401e85e9006e051c22d803b0c3a0c741dc9114807f0b44130800d030a016c33390a7000600fc1dc84ab094a14ac2b18565078e24541c7856b123e0bfc076403fab5a199c85394c5007a00dc130800d030a0124138803922c649243db92a50006051c02d82bb0016015491184850862552c01f852b09423084587847b1b0100fe00184a92f86021424a84930a36264401f80db078e0ddc84d94d3232100fe00197c30cce09341df803f09f5015633390a700064ba42ad867f08d61aec27f870d02c628cc1a182ff02420f1c2b397e8807b531433390a7000256b401e805505a2012202ac00d0a7501262c693950ba658a427181db0462159405992e909de298a01ec00d0c9100ce2b78051142100ae130802a801b10240038033000201fc130819b001a0af4168828f01321f34034804b02320c7c26591c4801b00cc147800d013a12aa006c033033600f404e816b000201fc0068119063e04d433d800b0a66032c071817f02060312006c0330336006401e82a3013a065c0008319063a0be4974811b090a02d42548495001a2644a20865901a900f6019819b00020984278803d00920af4168828f039a12ec04c80511e665afca58811d072601c201ec03309e254a4151803309e20a3c2558261007a00648b192490f7e1e0c01984ef09e2066c000807f2bbe0144799934100aa012c08c85e9063e446c15d805300c1015627780511e664d04130803d0032458c92487b9111e1aa40cd800106320c3c18e82f900a6015c86994c721a9014e02893471e6613c40cb96bf024246b432094b10b0e0e4c074864480671024a5e80af00660a3cb038475053e09840298049057a0b44a5c84bb06060262029c03300320a8c1309163051e11d414f800100fe00f492487bf0f060144799805530125afc22f82bb00ce12ac275934100a6018a033c4d900c1015600c826122c600f49248051268e3ccc3dc888f0d52581c23a800100fe087411584532c520154739857d2b0a5efc033822d08ae156ca46406782160aac07b8d9723c9018e01d804a806702bc019821d051e11d414f82613012018c16896bf013100ce1478475053e0984019806705a20264b5f98091db101a618c80a680cf00cc057806380320a8c1309163007a49243df878308b6002c1478475053e000403f980900a25afc799845f05760184029805f09d64d02030c00100fe012c08c8317026a41c4481917e80bf2dfc31881d10da9015e130862314d100ce1478475053e00640008261044608ac03696df006619c404c82d90dd246b41ca963909f201442c38f3309ea1284322403385460a3c14f80af003209848b1806d012e00cc92487b9111e08ac23a86a918121b0402884531e664d1cb1480551ce615f41c0840b09425aaa02ac00100fe09848d68053009604645348317298e4682029c0010cb234ea01fc6bb0b0e181c376403b88b60ee49a4401f803e0be2015c02b063e44b2015c29505f1007e18b916880274ebc1f2400f80260ebc00740138ea2038c1e89447001e0744a2a8875034a02fc05e805f2661003e31e80e3289207444f493550c2a00d443a92cb05ca0b8c03092f92c2e023a005c03f0016014c00f400b8002003c005802b01ee00846488c8d157e153c0098090803f002c640879b00162afc00f800f00aa00ea029c05300163204646802b01ee003c010807919221d1441d888b2caa03c429286f31911014e005802b001e008403c801f00a6001c88a402b801600ac640405584760224b29403f8016003c010861f192100ee2758c868057003c010801f0016324430f8abf09d613c46438b4f029e08ecbcf8799007603943c4401f8056002c007854f003d00ee2508c84805704cc000401f812204d40004013876e01a2007c00b001e004c1d1801f191e01cc1e283c100022f54b1b8062803f)))) (q (q (ReplayFast.packedGroup 6 0x3c6429581b712120292018c55b000e00841e3900109860292017c0211e664d02015d4c5054e029c2c680ba803b01b403980448023156c01e40038006004c27d40038006002c009802d0002001c00894c501320a9c333801d0e1a015200ec0070132199c01d86bb298a0a9c02882d702c6007401581f1104a001c16c934700cd00ae0a38037149230acaed806d05f207241f38611152624e4007401d800e02641a186670076531402882d7014e3ff4255961309324d1cab8858700ce0e5c23182d880231aa4001800b002600b4168801100565314003923f054e539400e88eb015100ae36a863104162dfa00ec0a72a5234ec047808d09be0242008c3a300262924005801d006e00ac2eb8901002100ae009802d005613d48348667007500ae001802d054e0a04168801300560efc27a816726be046c067896e8057000c0008007005a0074005805100550076a62869b005a058c00182d700260a9c00e83bf09ea41a49af82b705a2001c02d83eb00910076001802d054e1a6c0b182d1002613d48348167003a01441e392470075007616b80a70952584c24c858d051602ccbd68624802b15145e381d12dc9000e0018013051e00b423a800701324db4b5f4003802613ec009813d05a20a3c23a82d7005a1aa42738003002a0efc04d804d0036007469d95851ce50076147807f0096094411080788007004c09e828f054601fc005802d002a007402f8409015202ac00181ef05dd0076009802d26d90056009828f00fe002c016801526da017a00ac04701a5004e00984f1002a00740098001005a001c277802f0366014404c8c2b098a00e2017c01300a200b400a8001000e002c00e802b048e061479995e880570e8c15f95db026a01ac92c82e7006e18f40c2808b04e21fb43f792cb102222c49c18afa802b004c2788014803b004c2788013005a0054a6284ef054e4e54053862900ad00560098001000e00b41478197281600c400a809900a21b0435d8f332d7e46b4a5892a7037259341c980710936070430640158026065c018828f2816062404a809309de001c00c82d100a200541df83eb088225bc254808501da126c36085a4802b0b44009819700620a3ca058095012600641e381bd124e58ac058805324b21142009c02f0002001c00a8013054601fc016828f003a0164aef8099254e02e200ec037001618f41e88ddf003200b41d182d1057602f4015807d011a012c03c8043010201ec00e85dd0bb20f9c72b82530bf2206c09588d4805700dc9d9836103a22bea00ac09d002a004c147800b054601fc000802d032e018c04c80592bbe00ac8d696bf186e02aa031c013051e002c03f8001005a018c05095df0055018e1688013051e002c151807f0002006401695df005602ac97480b28057283428881d128c900560c98013800e5314016800100560a9c00a8059002616340324015805a00ac153931d00320b4400a8049014d005694a8d27002a1454505402b813a00b400080190016018c0d980b5023204d401540b5806e4ecc05a820b1629018e04e8ddf001600b400083a3017a02d408c859300c502d601b93b306c202d205ec0371b16115458a40bb8ab6029205cc0d5000501ce2148072816b082c57d402d8b5e0a84016408589560214294848480cf019c04c40adad620ecc1d88b4880c30a6445580608007000c5bb40ab80062952054c0032271029e0018718814b000c9874097800642ea048c0032269023e0019132811b000c89d408b80060c92040c00320b901f6001913c80f7000c88f40798006446203bc003217901d600190c080e7000c8a0406d80061752035c003217d01a6001855b2271019e08089810ce100261a9800880c3010402291cb1d3a46fc33580d680b3001c05c403f971e0d4c5bd403d800612e2016c29f005900ce003855b03fd00b636280a909f60dcc0168e3100fa0ccc33d402d8d8a02bc0038033000200f401683730006019c14b903b0af212ac254849909e655c420e84971216138c26e81bd04520bf4987402d852e0004019803d06a20a341b6800b1d4e00ac09a82f9005a290415e8924807b0d4401e8373002d00f600188ab01ea016401b927705b20aa4005802b07622bec4948d868067001c1b9800300c20a5c01987190316027427984ab0952138c24b849109320b4401f8484806700bc33d80330b621c2c68d82170b4200f2030c06700c20a5c1d18001051a0b44031802c80cf0084591406186e6000c030829707460004aed813525d242fa031c1352bb50186010824b006219ea02cc02104964154018801680af000c08340558cfa014433f404f87660e9457c402d8006458c91f8fdd2166430c860904d217600b472b40478b8a283c62588fb2ba500fe2a48705081a0e4201cc003020900ae01b8aad00b2304a00fc05d0216030c59e932f1685007622d801d0037006c01b400d8956129429b84910459000e000801f001a001c00194c500ad003600f800304c2013c0038001003e00fc130800d0bae0a9c01582d1007100fe0238003001a010418e8fde8073098400680392a9e1efc4108001008e000c02a92e90d524dbc32b803e80ab011c130800d007216740018075233e099c433404f800e0262023c30f062e046201fc00321aa0c748d0402b84c2007c00694c5054e000c01d92950b0a198400a828520d2) (q (ReplayFast.packedGroup 5 0x3e3455a86b7156500560018299005a0064008ca49001a002c00180010596151400a96e5178e18f4044946d172e253c4a893e5265e0e945c3400d800609b4005829b00020ae416682cf05960a640168051002213ac00e800d0082004c00f8089004e2c2c59a80251655007e056801f07e1009e1d683b326c22bc400fc2490d024d0a006c051001a007c1af953a803f2e641a98b82801b2dfc31e863101c60a640068005008a0224216801f16ea2e443bc93b506ba2194450843904ad007e3188299000a02245bf97392e8e00fc30e84a10215003614c83b7076617f412488ab292614bc00680f6803b0a1c2898e728023000c0288299005a004400cc041003200745cc94ed179100760448b3129da2c2a00cc02d00060b2c14d8013053201040058001076600641f88583172a24c449a93e500b900661d98089135e034a009c29901a20102008c00305960144136800b04de0a6c143800105720b341678299005a00440098019003a2e641a980c117050076044835f1615006600980030596014400580010032017400e83b307e2160c5ca8931126a4f9200ec0130032017404180870016038c016800305960b3c16682b900020a1c14d826f04da00440e28a4900a2011400e8583172a24d438d93e728aa18f4be385df12524abc43a953507b24b2c3ff821903520e1c172401d80060b2c14d8287059a0a6401680c116f90066009802d00060b2c16782cd05720004143829b04de002c13680110532022405140138002002c0288013003201745cc8591179100661af8db101f62c2a009c00300020b2c14c8005063600b416782cd05720a1c137800b04da004402883b300261c6c00c805d03a22e5200cca590292602402f401380060a1c16682cb005a1b5434d834d016e39ca008c0510532004400c80050026116200cd361219e02b418d871b061100460288299002200649b080890159006614c805100222924009801917262cf42ab84d0803301745248749265e2df49d4973f178a12ec2cd801f275611245de4013811205d4318848305f1004600283b326c2433c1db81028007004c057802d002253140038099003a000c010801309d61314abe842100660064b5f870d0199006601492450071004601582bb05a2006400e8003002600b40088027174e023c040807b00fa027c2cf8fd9038a110a013c00700060084009802d09d65314799855b0aca009c052401d803a00ae0918002803b000c01680070056007414780130002000c01680691db22e0200ec2a30002001c001802d09d600bc0558031003a0c6c03a8097085201da018c0030aca156c275801308ea001c16882bb0062) (ReplayFast.packedGroup 4 0x18f4a32946d2da628f451c93e4803b53c411a859a8037000c165805100420a64016800d0366002c000836107625a940738c44803300843778003059a0b3c1658299000a01140bb8eb1144a10bc25480b30b3204242438f6523e500460018299059600b400681b300160a1c00082cd059e00441148019013a005615f8015219d00661b083532d4e502c0fe40158e364d8400a83b71b6a28fc52182e8802b30644b0895d05d1004604e829b050e19ec14c8005008a10bca0588ab02ee02cc00381090a720be40118311234d0036001802d001a004400a809b08850056016800305960004006801104de0a6c14382b9059a0b3c00a9245185601bc5248018802b051c01b907d008a472c8c1916d002a22ac2ee861504aa16f435491bf0642195433c4019806e051c3a2800b0006000416592450766361c50e8afb14320ba200ac299008241f402291cb22da22ac01a801b044246fa008cd3b174e014400e400d80060a6c00082b9059a0b2c14c802d0022008400680410026005404480ad00de0fc200ac02126c201bc0278b0b075a2bc2006c01100420034001826f050e00b42df4011801a000c14d800105960a640168a490022010400980150136006400f8583172e15c45ca401f87623e341498b468033292404480191612036455540198762))) (q (ReplayFast.packedGroup 3 0x14028801d01a9002614c84f101aa001c6ab400580060b2c14c802d001a06cc0008011185600140a3800b006e18f4136826f050e0ae416682cf057e00249d980d52f8e166c25b8dc508964cbc6c24009857e00dc0b586a9281607640048d87143a28640078c128023000c14c82cb005a00340d9826d00160a6c143800105720044009809d057e005402884a909e603bc66796bd181618f4a3694ed2da6306a00ac003059600b414d801100260a6400681b30452002c00090cf29da0052008c00305320b2c016800d036609b4005826f05360a1c00082b9059a0b3c008802100a20afc00b801900360074506851115ca) (q (ReplayFast.packedGroup 1 0xb3416782cb053200b40008287053600340b581b3002200140308c2b1482521c003931c800b004400182cb005a0034136826f050e0ae416682cf0012) (ReplayFast.packedGroup 0 0x30572)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35283 : (runProg 6 (evenMask 217) (s35283,get4 s35283 0) p35283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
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
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h42 h46 h84 h86 h88 h90 h100 h104 h106 h108 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z6773,(R u1 Z3 1)⟩,⟨Z723,Z4454,Z7709,Z723⟩,⟨Z1735,Z5118,Z1735,Z1735⟩,⟨(R u113 Z2731 113),(R Z5814 u120 120),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z146,Z3764,Z6974,Z146⟩,⟨(R u84 Z952 84),Z4720,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1966 104),(R (R (R Z5454 u87 87) u96 96) u100 100),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),Z6058,(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩⟩,⟨⟨Z406,(R (R Z3995 u72 72) u90 90),(R Z7133 u46 46),Z406⟩,⟨Z1274,(R (R Z4853 u72 72) u96 96),Z1274,Z1274⟩,⟨(R Z2316 u46 46),(R Z5553 u90 90),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u122 Z3209 122),Z6262,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4316 u87 87) u90 90),Z7412,(R Z591 u44 44)⟩,⟨Z1464,Z4989,Z1464,Z1464⟩,⟨(R u113 Z2529 113),(R (R Z5709 u96 96) u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,Z6546,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3639,(R Z6825 u46 46),(R u65 Z25 65)⟩,⟨(R u79 Z745 79),(R Z4518 u96 96),(R Z7763 u46 46),(R u79 Z745 79)⟩,⟨(R Z1812 u100 100),(R Z5149 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2775 u22 22),(R Z5869 u120 120),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,Z7006,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4749 u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2058 104),(R Z5480 u87 87),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u127 Z3061 127),Z6102,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4040 u72 72) u120 120),Z7191,(R u65 Z452 65)⟩,⟨(R Z1311 u58 58),(R Z4878 u72 72),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2376,(R Z5579 u90 90),Z2376,Z2376⟩,⟨(R u63 Z3238 63),Z6326,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4340 u87 87),Z7569,(R u15 Z619 15)⟩,⟨Z1499,(R Z5016 u100 100),Z1499,Z1499⟩,⟨(R u49 Z2548 49),(R Z5739 u96 96),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3445,Z6595,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z6854,(R u1 Z42 1)⟩,⟨(R u15 Z766 15),(R Z4550 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1896,Z5183,Z1896,Z1896⟩,⟨(R u127 Z2846 127),Z5967,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z260,Z3868,Z7050,Z260⟩,⟨(R u86 Z1108 86),(R (R (R Z4803 u72 72) u87 87) u100 100),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2130 u106 106),(R Z5515 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 (R u108 Z3109 108) 122),Z6158,(R u122 (R u108 Z3109 108) 122),(R u122 (R u108 Z3109 108) 122)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4092,Z7239,(R (R Z508 u90 90) u106 106)⟩,⟨Z1371,Z4912,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5604 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),Z6438,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4377 u90 90) u96 96),Z7634,(R u79 Z660 79)⟩,⟨(R u86 Z1535 86),(R Z5044 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2609 49),(R (R Z5758 u100 100) u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3496,(R Z6695 u46 46),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R Z6913 u46 46),(R u1 Z91 1)⟩,⟨Z864,Z4633,Z864,Z864⟩,⟨Z1934,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1934,Z1934⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6015 u46 46),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u15 Z305 15),Z3922,Z7108,(R u15 Z305 15)⟩,⟨(R Z1151 u24 24),(R (R Z4822 u72 72) u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2219 108),(R (R Z5533 u90 90) u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3154 127),Z6203,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4147 u96 96),(R Z7288 u46 46),(R u79 Z551 79)⟩,⟨Z1407,(R Z4967 u90 90),Z1407,Z1407⟩,⟨(R u104 Z2495 104),(R Z5659 u96 96),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3318,Z6494,Z3318,Z3318⟩⟩,⟨⟨Z705,(R (R Z4411 u90 90) u120 120),(R Z7663 u46 46),Z705⟩,⟨(R Z1630 u24 24),(R Z5100 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2664,(R Z5785 u100 100),Z2664,Z2664⟩,⟨Z3543,Z6736,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3602,Z6790,(R u1 Z7 1)⟩,⟨(R u15 Z730 15),(R Z4470 u96 96),(R Z7727 u46 46),(R u15 Z730 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5129,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2739 113),(R Z5825 u120 120),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z159,Z3773,Z6982,Z159⟩,⟨(R u84 Z999 84),(R (R Z4736 u72 72) u87 87),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1990,(R (R Z5459 u87 87) u96 96),Z1990,Z1990⟩,⟨(R u63 Z3024 63),Z6066,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4002 u72 72),Z7142,(R u1 Z420 1)⟩,⟨(R Z1286 u90 90),(R (R Z4857 u72 72) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2327,(R Z5557 u90 90),Z2327,Z2327⟩,⟨(R u122 Z3215 122),Z6282,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4324 u87 87),Z7431,(R u108 Z600 108)⟩,⟨Z1471,Z5001,Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R (R (R Z5714 u96 96) u100 100) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,Z6558,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,Z6830,(R u65 Z29 65)⟩,⟨(R u79 Z750 79),(R Z4530 u96 96),(R Z7791 u46 46),(R u79 Z750 79)⟩,⟨Z1821,(R Z5155 u100 100),Z1821,Z1821⟩,⟨(R Z2779 u22 22),Z5891,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,Z7024,(R u65 Z225 65)⟩,⟨Z1023,(R Z4756 u72 72),Z1023,Z1023⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R (R Z5496 u87 87) u120 120),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120)⟩,⟨Z3071,Z6118,Z3071,Z3071⟩⟩,⟨⟨Z465,(R Z4064 u87 87),Z7218,Z465⟩,⟨Z1341,(R Z4892 u72 72),Z1341,Z1341⟩,⟨Z2383,(R Z5583 u90 90),Z2383,Z2383⟩,⟨(R u63 Z3244 63),Z6339,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4355 u87 87),(R Z7584 u46 46),(R u15 Z630 15)⟩,⟨Z1504,(R Z5020 u100 100),Z1504,Z1504⟩,⟨(R u113 Z2570 113),(R Z5743 u96 96),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3456,Z6618,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R Z6879 u46 46),(R u65 Z62 65)⟩,⟨(R u79 Z788 79),(R Z4572 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1901,(R Z5190 u120 120),Z1901,Z1901⟩,⟨Z2870,Z5979,Z2870,Z2870⟩⟩,⟨⟨(R Z272 u22 22),Z3876,Z7058,(R Z272 u22 22)⟩,⟨(R u86 Z1112 86),(R (R Z4809 u72 72) u87 87),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2135,(R Z5520 u90 90),Z2135,Z2135⟩,⟨(R u108 Z3116 108),Z6170,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z512,Z4108,Z7246,Z512⟩,⟨Z1389,Z4920,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5611 u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z6453,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z677,(R (R Z4381 u90 90) u100 100),Z7640,Z677⟩,⟨Z1553,Z5053,Z1553,Z1553⟩,⟨(R u113 Z2623 113),(R Z5763 u100 100),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,Z6714,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,Z6922,(R u1 Z104 1)⟩,⟨(R Z888 u20 20),Z4676,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1951 104),(R Z5439 u87 87),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2952 113),Z6023,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3939,(R Z7114 u46 46),(R u15 Z317 15)⟩,⟨Z1236,(R (R Z4827 u72 72) u96 96),Z1236,Z1236⟩,⟨Z2241,(R (R Z5538 u90 90) u96 96),Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R Z6219 u46 46),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z562,Z4153,Z7321,Z562⟩,⟨(R Z1419 u20 20),(R Z4971 u90 90),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u49 Z2510 49),(R Z5663 u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,Z6503,Z3324,Z3324⟩⟩,⟨⟨Z709,(R Z4415 u90 90),Z7675,Z709⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5104 u90 90) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u20 20),Z5790,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3559,Z6740,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,Z6809,(R u1 Z16 1)⟩,⟨(R u15 Z734 15),Z4498,Z7735,(R u15 Z734 15)⟩,⟨Z1786,Z5137,Z1786,Z1786⟩,⟨Z2750,(R Z5832 u120 120),Z2750,Z2750⟩⟩,⟨⟨(R Z167 u20 20),Z3795,Z6989,(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4740 u72 72) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2004 104),(R (R Z5463 u87 87) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3035 63),Z6078,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4014 u72 72),(R Z7159 u46 46),(R u65 Z434 65)⟩,⟨Z1291,(R (R Z4862 u72 72) u100 100),Z1291,Z1291⟩,⟨Z2331,(R (R Z5563 u90 90) u120 120),Z2331,Z2331⟩,⟨(R u122 Z3221 122),Z6298,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4328 u87 87) u96 96),(R Z7449 u46 46),(R u108 Z604 108)⟩,⟨Z1483,(R Z5006 u96 96),Z1483,Z1483⟩,⟨(R u113 Z2537 113),(R Z5721 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,Z6570,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,Z6836,(R u65 Z34 65)⟩,⟨(R u79 Z757 79),(R Z4538 u96 96),(R Z7812 u46 46),(R u79 Z757 79)⟩,⟨Z1871,Z5161,Z1871,Z1871⟩,⟨(R u86 Z2798 86),Z5943,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,Z7034,(R u65 Z233 65)⟩,⟨(R Z1048 u22 22),(R Z4764 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2086 42),(R Z5505 u87 87),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R Z3093 u58 58),Z6127,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4077 u96 96),Z7227,(R u42 Z474 42)⟩,⟨Z1349,(R Z4900 u72 72),Z1349,Z1349⟩,⟨Z2390,(R Z5587 u96 96),Z2390,Z2390⟩,⟨(R u127 Z3252 127),Z6406,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4361 u87 87),Z7591,(R u79 Z645 79)⟩,⟨Z1512,Z5025,Z1512,Z1512⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z5749 u96 96),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3464,(R Z6659 u46 46),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3701,Z6890,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4585 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1918,(R (R Z5419 u87 87) u90 90),Z1918,Z1918⟩,⟨(R (R Z2884 u24 24) u40 40),Z5990,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z283 86),Z3880,Z7096,(R u86 Z283 86)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4813 u72 72) u90 90),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),(R Z5524 u90 90),(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58)⟩,⟨(R u63 Z3127 63),Z6186,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4115,(R Z7253 u46 46),(R u15 Z524 15)⟩,⟨Z1394,(R (R Z4956 u87 87) u100 100),Z1394,Z1394⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z5621,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3272 63),Z6459,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4390 u90 90),Z7646,(R Z693 u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5088 u87 87) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R Z5775 u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,Z6721,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,Z6959,(R u65 Z118 65)⟩,⟨Z917,Z4694,Z917,Z917⟩,⟨Z1957,(R (R Z5444 u87 87) u100 100),Z1957,Z1957⟩,⟨(R u113 Z2958 113),Z6035,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z3974 u72 72),Z7119,(R (R Z349 u72 72) u87 87)⟩,⟨Z1248,(R (R Z4838 u72 72) u96 96),Z1248,Z1248⟩,⟨(R u108 Z2287 108),(R (R Z5542 u90 90) u100 100),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3186,Z6227,Z3186,Z3186⟩⟩,⟨⟨Z573,Z4173,Z7343,Z573⟩,⟨Z1430,(R Z4977 u90 90),Z1430,Z1430⟩,⟨(R u49 Z2518 49),Z5676,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,Z6521,Z3328,Z3328⟩⟩,⟨⟨Z715,(R Z4419 u90 90),Z7688,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5109 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z5803,Z2700,Z2700⟩,⟨Z3572,Z6752,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z6819,(R u65 Z21 65)⟩,⟨(R u15 Z741 15),(R (R Z4513 u96 96) u100 100),Z7746,(R u15 Z741 15)⟩,⟨Z1791,(R (R Z5145 u96 96) u120 120),Z1791,Z1791⟩,⟨Z2764,(R Z5857 u120 120),Z2764,Z2764⟩⟩,⟨⟨Z194,Z3811,Z6995,Z194⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4745 u72 72),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2010 104),(R (R Z5471 u87 87) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3050 127),Z6090,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4032 u72 72),Z7176,(R u65 Z446 65)⟩,⟨Z1299,(R Z4870 u72 72),Z1299,Z1299⟩,⟨Z2343,(R (R Z5574 u90 90) u120 120),Z2343,Z2343⟩,⟨(R u63 Z3233 63),Z6310,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4334 u87 87),Z7466,(R u108 Z610 108)⟩,⟨Z1494,(R Z5011 u96 96),Z1494,Z1494⟩,⟨(R u49 Z2542 49),(R Z5726 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,(R Z6587 u46 46),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,Z6845,(R u1 Z38 1)⟩,⟨(R u15 Z762 15),(R Z4545 u96 96),Z7840,(R u15 Z762 15)⟩,⟨Z1886,Z5166,Z1886,Z1886⟩,⟨(R u63 Z2811 63),Z5959,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z244,Z3862,Z7042,Z244⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R (R Z4799 u72 72) u87 87) u90 90),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2099,(R Z5509 u90 90),Z2099,Z2099⟩,⟨(R (R Z3097 u44 44) u58 58),Z6138,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨Z486,(R Z4081 u100 100),(R Z7234 u46 46),Z486⟩,⟨Z1356,(R Z4907 u90 90),Z1356,Z1356⟩,⟨(R Z2397 u106 106),Z5597,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3257 127),Z6418,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4372 u90 90),Z7602,(R u79 Z656 79)⟩,⟨(R Z1522 u22 22),Z5030,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2596 49),(R Z5753 u100 100),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3489,Z6667,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z6898,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4606,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,(R (R Z5423 u87 87) u90 90),Z1923,Z1923⟩,⟨(R u49 Z2927 49),Z5999,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3886,(R Z7103 u46 46),(R u86 Z293 86)⟩,⟨(R u86 Z1127 86),(R (R Z4817 u72 72) u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2212 u44 44),(R (R Z5529 u90 90) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),Z6196,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4140,Z7262,(R u79 Z543 79)⟩,⟨Z1400,(R (R Z4963 u87 87) u120 120),Z1400,Z1400⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5650 u120 120),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3293 127),(R Z6479 u46 46),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4404 u90 90),Z7654,(R Z697 u46 46)⟩,⟨Z1619,(R Z5093 u87 87),Z1619,Z1619⟩,⟨Z2652,(R (R Z5780 u100 100) u120 120),Z2652,Z2652⟩,⟨Z3536,Z6728,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R Z6967 u46 46),(R u65 Z129 65)⟩,⟨(R Z939 u20 20),Z4706,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z1962 104),(R Z5450 u87 87),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z6050,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3980 u72 72),Z7126,(R (R Z376 u24 24) u40 40)⟩,⟨Z1257,(R Z4848 u72 72),Z1257,Z1257⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),(R (R Z5547 u90 90) u100 100),(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨(R Z3201 u46 46),Z6250,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z587 u44 44),Z4181,Z7354,(R Z587 u44 44)⟩,⟨Z1452,Z4982,Z1452,Z1452⟩,⟨(R u113 Z2525 113),(R Z5705 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,Z6534,Z3352,Z3352⟩⟩,⟨⟨Z719,(R Z4428 u96 96),Z7695,Z719⟩,⟨(R u42 Z1723 42),(R Z5113 u90 90),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2707 49),Z5807,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3582,Z6758,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z6781,(R u1 Z4 1)⟩,⟨(R u15 Z726 15),Z4456,Z7710,(R u15 Z726 15)⟩,⟨Z1757,Z5126,Z1757,Z1757⟩,⟨(R u113 Z2732 113),(R Z5815 u120 120),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z148,Z3765,(R Z6978 u46 46),Z148⟩,⟨(R u84 Z953 84),(R Z4722 u120 120),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1968,(R (R Z5455 u87 87) u96 96),Z1968,Z1968⟩,⟨Z3018,Z6059,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3996 u72 72) u90 90),Z7134,(R u1 Z408 1)⟩,⟨(R Z1282 u90 90),(R (R Z4854 u72 72) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2318 u46 46),(R Z5554 u90 90),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u122 Z3210 122),Z6270,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z593,(R Z4318 u87 87),Z7423,Z593⟩,⟨Z1465,Z4990,Z1465,Z1465⟩,⟨(R u113 Z2530 113),(R (R Z5711 u96 96) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,Z6547,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,Z6826,(R u65 Z26 65)⟩,⟨(R u79 Z747 79),(R Z4520 u96 96),(R Z7764 u46 46),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),(R Z5151 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2776 u22 22),(R Z5870 u120 120),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z211 1),Z3826,Z7007,(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4750 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),(R Z5486 u87 87),(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R u127 Z3062 127),Z6103,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R Z4046 u72 72),Z7192,Z455⟩,⟨(R Z1312 u58 58),(R Z4881 u72 72),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2377,(R Z5580 u90 90),Z2377,Z2377⟩,⟨(R u63 Z3239 63),(R Z6334 u46 46),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4346 u87 87),Z7575,(R u15 Z620 15)⟩,⟨Z1500,(R Z5017 u100 100),Z1500,Z1500⟩,⟨(R u49 Z2551 49),(R (R Z5740 u96 96) u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,Z6607,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,(R Z6870 u46 46),(R u1 Z43 1)⟩,⟨(R u15 Z767 15),(R Z4551 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,(R Z5187 u120 120),Z1897,Z1897⟩,⟨(R u127 Z2849 127),Z5970,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z262,Z3873,Z7051,Z262⟩,⟨(R u86 Z1109 86),(R (R Z4804 u72 72) u87 87),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R Z2131 u106 106),(R Z5517 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u122 (R u108 Z3111 108) 122),Z6159,(R u122 (R u108 Z3111 108) 122),(R u122 (R u108 Z3111 108) 122)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4098,Z7242,(R (R Z509 u90 90) u106 106)⟩,⟨Z1381,Z4917,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5605 u96 96) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z6442,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,(R (R Z4378 u90 90) u96 96),Z7635,Z669⟩,⟨Z1536,Z5047,Z1536,Z1536⟩,⟨(R u49 Z2610 49),(R Z5759 u100 100),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z6702,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,Z6914,(R u1 Z92 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4638 u120 120),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1943,(R (R Z5429 u87 87) u90 90),Z1943,Z1943⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6018,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3930 u96 96),Z7109,(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),(R (R (R Z4823 u72 72) u90 90) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2223 108),(R (R Z5534 u90 90) u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3162 127),Z6210,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4148 u96 96),Z7290,(R u79 Z555 79)⟩,⟨Z1410,(R (R Z4968 u90 90) u96 96),Z1410,Z1410⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R Z5660 u96 96) u120 120),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3319,Z6495,Z3319,Z3319⟩⟩,⟨⟨Z706,(R (R Z4412 u90 90) u120 120),Z7664,Z706⟩,⟨(R Z1631 u24 24),(R Z5101 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2669 u20 20),(R (R Z5786 u100 100) u120 120),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3553,Z6737,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3613,Z6806,(R u1 Z8 1)⟩,⟨(R u15 Z731 15),(R Z4472 u96 96),(R Z7728 u46 46),(R u15 Z731 15)⟩,⟨(R Z1763 u106 106),Z5134,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2743 113),Z5826,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3774,Z6984,(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),(R (R Z4737 u72 72) u90 90),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1998 u40 40),(R (R Z5460 u87 87) u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3025 63),Z6067,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4006 u72 72) u96 96),(R Z7148 u46 46),(R u1 Z423 1)⟩,⟨Z1287,(R (R Z4858 u72 72) u96 96),Z1287,Z1287⟩,⟨Z2328,(R Z5558 u90 90),Z2328,Z2328⟩,⟨(R u122 Z3216 122),Z6283,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4325 u87 87) u96 96),Z7432,(R u108 Z601 108)⟩,⟨Z1478,(R (R Z5002 u96 96) u100 100),Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R (R Z5715 u96 96) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,Z6559,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,Z6831,(R u65 Z30 65)⟩,⟨(R u79 Z751 79),(R Z4532 u96 96),(R Z7792 u46 46),(R u79 Z751 79)⟩,⟨Z1822,(R Z5156 u100 100),Z1822,Z1822⟩,⟨(R u86 Z2788 86),Z5907,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,Z7025,(R u65 Z226 65)⟩,⟨Z1037,(R (R Z4757 u72 72) u96 96),Z1037,Z1037⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R Z5499 u87 87),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120)⟩,⟨Z3080,Z6119,Z3080,Z3080⟩⟩,⟨⟨(R u42 Z466 42),(R Z4066 u90 90),(R Z7223 u46 46),(R u42 Z466 42)⟩,⟨Z1343,(R Z4893 u72 72),Z1343,Z1343⟩,⟨Z2384,(R (R Z5584 u90 90) u120 120),Z2384,Z2384⟩,⟨(R u63 Z3247 63),Z6342,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4356 u87 87),Z7585,(R u15 Z631 15)⟩,⟨Z1506,Z5021,Z1506,Z1506⟩,⟨(R u113 Z2571 113),(R Z5745 u96 96),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3458,Z6619,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,Z6881,(R u65 Z63 65)⟩,⟨(R u79 Z791 79),(R Z4576 u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1905,(R Z5191 u120 120),Z1905,Z1905⟩,⟨(R Z2880 u40 40),Z5982,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z273 u22 22),Z3877,(R Z7064 u46 46),(R Z273 u22 22)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u42 Z2145 42),(R (R Z5521 u90 90) u96 96),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3124,Z6171,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z513 15),(R Z4110 u120 120),Z7248,(R u15 Z513 15)⟩,⟨Z1390,(R (R Z4952 u87 87) u90 90),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5615 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z6454,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z682,(R (R Z4383 u90 90) u100 100),Z7641,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5054 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R Z5764 u100 100),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,Z6718,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,Z6934,(R u65 Z115 65)⟩,⟨(R Z889 u22 22),Z4680,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z1952 104),(R (R Z5440 u87 87) u120 120),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u113 Z2953 113),Z6030,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3943,Z7115,(R u15 Z320 15)⟩,⟨Z1239,(R (R Z4828 u72 72) u100 100),Z1239,Z1239⟩,⟨(R u108 Z2274 108),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3166 127),Z6222,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z565,Z4155,Z7322,Z565⟩,⟨(R Z1420 u20 20),(R Z4973 u90 90),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2511 49),(R (R Z5669 u100 100) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,Z6510,Z3325,Z3325⟩⟩,⟨⟨Z710,(R Z4416 u90 90),(R Z7682 u46 46),Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5105 u90 90) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2682 84),Z5791,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3561,(R Z6744 u46 46),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,Z6815,(R u1 Z18 1)⟩,⟨(R u15 Z735 15),Z4500,(R Z7737 u46 46),(R u15 Z735 15)⟩,⟨Z1787,(R (R Z5138 u96 96) u100 100),Z1787,Z1787⟩,⟨Z2753,Z5834,Z2753,Z2753⟩⟩,⟨⟨(R u84 Z175 84),Z3799,Z6990,(R u84 Z175 84)⟩,⟨(R u84 Z1004 84),(R (R Z4741 u72 72) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2006 104),(R (R Z5464 u87 87) u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3037 63),Z6079,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4018 u72 72),(R Z7167 u46 46),(R u65 Z437 65)⟩,⟨Z1293,(R (R (R Z4865 u72 72) u100 100) u120 120),Z1293,Z1293⟩,⟨Z2338,(R Z5564 u90 90),Z2338,Z2338⟩,⟨(R u122 Z3222 122),Z6302,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4329 u87 87) u100 100),Z7450,(R u108 Z606 108)⟩,⟨Z1490,(R Z5008 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2538 113),(R (R Z5722 u96 96) u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3415,Z6571,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3663,Z6837,Z35⟩,⟨(R u15 Z759 15),(R Z4540 u96 96),(R Z7813 u46 46),(R u15 Z759 15)⟩,⟨Z1873,(R Z5162 u120 120),Z1873,Z1873⟩,⟨(R u86 Z2799 86),Z5954,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,Z7037,(R u65 Z237 65)⟩,⟨(R u86 Z1057 86),(R (R Z4765 u72 72) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2087 42),(R (R Z5506 u87 87) u120 120),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R (R Z3094 u44 44) u58 58),Z6130,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4078 u96 96),Z7228,(R u42 Z475 42)⟩,⟨Z1350,(R (R Z4901 u72 72) u120 120),Z1350,Z1350⟩,⟨Z2394,(R Z5588 u100 100),Z2394,Z2394⟩,⟨(R u127 Z3253 127),Z6410,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4363 u87 87),(R Z7593 u46 46),(R u79 Z646 79)⟩,⟨Z1513,(R Z5026 u120 120),Z1513,Z1513⟩,⟨(R u122 (R u113 Z2576 113) 122),(R (R Z5750 u96 96) u120 120),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3465,Z6662,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,Z6891,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4587 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1919,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1919,Z1919⟩,⟨(R (R Z2885 u24 24) u40 40),Z5991,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z290 86),Z3881,Z7097,(R u86 Z290 86)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4814 u72 72) u90 90),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),(R Z5526 u90 90),(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58)⟩,⟨(R u63 Z3128 63),Z6190,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4130 u87 87),Z7254,(R u15 Z525 15)⟩,⟨Z1395,(R Z4957 u87 87),Z1395,Z1395⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z5623,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3273 63),Z6462,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4392 u90 90),(R Z7648 u46 46),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5090 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z5776 u100 100) u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3522,Z6722,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z6960,(R u65 Z126 65)⟩,⟨Z934,Z4696,Z934,Z934⟩,⟨Z1959,(R Z5445 u87 87),Z1959,Z1959⟩,⟨(R u122 Z2992 122),Z6038,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z354,(R Z3975 u72 72),Z7120,Z354⟩,⟨Z1251,(R (R Z4839 u72 72) u100 100),Z1251,Z1251⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R (R Z5543 u90 90) u100 100),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R (R Z3198 u46 46) u58 58),Z6234,(R (R Z3198 u46 46) u58 58),(R (R Z3198 u46 46) u58 58)⟩⟩,⟨⟨Z577,Z4174,Z7345,Z577⟩,⟨(R u84 Z1440 84),(R Z4978 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2519 49),Z5678,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3335,Z6522,Z3335,Z3335⟩⟩,⟨⟨Z716,Z4422,Z7689,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5110 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),(R Z5804 u120 120),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3575,Z6753,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z6820,(R u65 Z22 65)⟩,⟨(R u79 Z742 79),(R (R Z4514 u96 96) u100 100),(R Z7755 u46 46),(R u79 Z742 79)⟩,⟨Z1808,(R Z5146 u96 96),Z1808,Z1808⟩,⟨Z2765,Z5859,Z2765,Z2765⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R Z6997 u46 46),(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4746 u72 72),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2013 104),(R (R Z5472 u87 87) u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3051 127),Z6091,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4034 u72 72),Z7177,(R u65 Z447 65)⟩,⟨Z1300,(R Z4871 u72 72),Z1300,Z1300⟩,⟨Z2344,(R Z5575 u90 90),Z2344,Z2344⟩,⟨(R u63 Z3234 63),Z6311,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4337 u87 87),(R Z7484 u46 46),(R u108 Z611 108)⟩,⟨Z1495,(R Z5012 u100 100),Z1495,Z1495⟩,⟨(R u49 Z2544 49),(R Z5728 u96 96),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,Z6590,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,Z6846,(R u1 Z39 1)⟩,⟨(R u15 Z763 15),(R Z4546 u96 96),(R Z7849 u46 46),(R u15 Z763 15)⟩,⟨Z1892,Z5168,Z1892,Z1892⟩,⟨(R u63 Z2814 63),Z5962,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3863,Z7043,Z247⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4800 u72 72) u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2109,(R (R Z5510 u90 90) u96 96),Z2109,Z2109⟩,⟨(R u122 (R u108 Z3100 108) 122),Z6139,(R u122 (R u108 Z3100 108) 122),(R u122 (R u108 Z3100 108) 122)⟩⟩,⟨⟨Z496,(R Z4084 u100 100),Z7235,Z496⟩,⟨Z1357,Z4908,Z1357,Z1357⟩,⟨(R Z2399 u106 106),(R (R Z5598 u96 96) u100 100),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3259 127),Z6419,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4374 u90 90),(R Z7628 u46 46),(R u79 Z657 79)⟩,⟨(R Z1525 u22 22),Z5031,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2597 49),(R Z5755 u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,(R Z6690 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z6899,Z87⟩,⟨(R u113 (R u65 Z853 65) 113),Z4608,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1924,(R (R Z5425 u87 87) u90 90),Z1924,Z1924⟩,⟨(R u49 Z2929 49),Z6006,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z295 u72 72),(R Z3895 u72 72),Z7104,(R Z295 u72 72)⟩,⟨Z1141,(R (R Z4818 u72 72) u90 90),Z1141,Z1141⟩,⟨(R Z2214 u44 44),(R Z5530 u90 90),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),Z6198,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4142,(R Z7268 u46 46),(R u79 Z544 79)⟩,⟨Z1401,(R Z4964 u87 87),Z1401,Z1401⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z5651 u120 120),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3296 127),Z6482,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z702,(R Z4406 u90 90),(R Z7656 u46 46),Z702⟩,⟨(R Z1627 u24 24),(R Z5094 u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2653,(R Z5782 u100 100),Z2653,Z2653⟩,⟨Z3538,Z6729,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,Z6969,(R u65 Z130 65)⟩,⟨(R Z940 u20 20),(R Z4710 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1963 104),(R (R Z5451 u87 87) u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),Z6051,(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z3990 u72 72) u87 87),Z7128,(R (R Z377 u24 24) u40 40)⟩,⟨Z1259,(R (R (R Z4849 u72 72) u96 96) u100 100),Z1259,Z1259⟩,⟨(R u108 (R (R Z2294 u100 100) u106 106) 108),(R (R (R Z5548 u90 90) u100 100) u120 120),(R u108 (R (R Z2294 u100 100) u106 106) 108),(R u108 (R (R Z2294 u100 100) u106 106) 108)⟩,⟨(R (R Z3202 u46 46) u58 58),Z6254,(R (R Z3202 u46 46) u58 58),(R (R Z3202 u46 46) u58 58)⟩⟩,⟨⟨(R Z588 u44 44),Z4183,Z7360,(R Z588 u44 44)⟩,⟨Z1454,Z4983,Z1454,Z1454⟩,⟨(R u113 Z2526 113),(R Z5706 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z6535,Z3357,Z3357⟩⟩,⟨⟨Z720,(R Z4432 u100 100),(R Z7701 u46 46),Z720⟩,⟨(R u42 Z1726 42),(R Z5114 u90 90),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u49 Z2718 49),Z5809,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3585,(R Z6760 u46 46),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z6783,(R u1 Z5 1)⟩,⟨(R u15 Z727 15),(R Z4458 u120 120),(R Z7719 u46 46),(R u15 Z727 15)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5127 u96 96),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2733 113),Z5823,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z152,Z3767,Z6979,Z152⟩,⟨(R Z969 u87 87),(R Z4726 u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1975,(R (R Z5456 u87 87) u96 96),Z1975,Z1975⟩,⟨(R u63 Z3019 63),Z6062,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3998 u72 72),Z7135,(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),(R (R Z4855 u72 72) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2319 u46 46),(R Z5555 u90 90),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3213,Z6271,Z3213,Z3213⟩⟩,⟨⟨Z594,(R Z4320 u87 87),Z7424,Z594⟩,⟨Z1467,(R Z4991 u96 96),Z1467,Z1467⟩,⟨(R u113 Z2531 113),(R (R Z5712 u96 96) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,(R Z6554 u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,Z6827,(R u65 Z27 65)⟩,⟨(R u79 Z748 79),(R Z4522 u96 96),Z7766,(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),(R Z5153 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2777 u22 22),Z5883,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3827,(R Z7012 u46 46),(R u1 Z213 1)⟩,⟨(R u84 Z1016 84),(R (R Z4753 u72 72) u87 87),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R Z5487 u87 87),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120)⟩,⟨(R u127 Z3063 127),Z6106,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,Z4052,Z7215,Z459⟩,⟨(R Z1313 u58 58),(R Z4889 u72 72),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2378,(R (R Z5581 u90 90) u120 120),Z2378,Z2378⟩,⟨(R u63 Z3241 63),(R Z6335 u46 46),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4353 u87 87),Z7576,(R u15 Z621 15)⟩,⟨Z1501,(R (R Z5018 u100 100) u120 120),Z1501,Z1501⟩,⟨(R u113 Z2568 113),(R Z5741 u96 96),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3452,(R Z6614 u46 46),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,Z6871,(R u1 Z44 1)⟩,⟨(R u15 Z768 15),(R Z4552 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1899,Z5188,Z1899,Z1899⟩,⟨(R (R Z2855 u87 87) u120 120),Z5971,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R Z270 u22 22),Z3874,Z7055,(R Z270 u22 22)⟩,⟨(R u86 Z1110 86),(R (R Z4805 u72 72) u87 87),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2133 u106 106),(R (R Z5518 u90 90) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u122 (R u108 Z3113 108) 122),Z6162,(R u122 (R u108 Z3113 108) 122),(R u122 (R u108 Z3113 108) 122)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4100,(R Z7244 u46 46),(R (R Z510 u90 90) u106 106)⟩,⟨Z1382,(R Z4918 u120 120),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5606 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z6443,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,(R (R Z4379 u90 90) u96 96),Z7637,Z671⟩,⟨(R u86 Z1546 86),(R Z5051 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2621 113),(R Z5760 u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,Z6703,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3721,Z6915,(R u1 Z100 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4640 u120 120),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5430 u87 87) u90 90),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6019,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3931 u96 96),Z7110,(R u15 Z309 15)⟩,⟨(R Z1154 u24 24),(R (R Z4824 u72 72) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2224 108),(R (R Z5536 u90 90) u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3163 127),Z6211,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4150 u100 100),Z7295,(R u79 Z556 79)⟩,⟨Z1413,(R (R Z4969 u90 90) u100 100),Z1413,Z1413⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5661 u96 96),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3320,Z6498,Z3320,Z3320⟩⟩,⟨⟨Z707,(R Z4413 u90 90),Z7665,Z707⟩,⟨Z1659,(R Z5102 u90 90),Z1659,Z1659⟩,⟨(R Z2670 u20 20),(R (R Z5787 u100 100) u120 120),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3555,Z6738,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,Z6807,(R u1 Z9 1)⟩,⟨(R u15 Z732 15),(R Z4476 u100 100),Z7730,(R u15 Z732 15)⟩,⟨Z1765,(R Z5135 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z5827,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3793,Z6986,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4738 u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2001 u40 40),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3030 63),Z6070,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4008 u72 72) u96 96),Z7149,(R u1 Z424 1)⟩,⟨Z1289,(R (R Z4859 u72 72) u100 100),Z1289,Z1289⟩,⟨Z2329,(R Z5560 u90 90),Z2329,Z2329⟩,⟨Z3219,Z6286,Z3219,Z3219⟩⟩,⟨⟨Z602,(R (R Z4326 u87 87) u96 96),Z7442,Z602⟩,⟨Z1479,(R Z5003 u96 96),Z1479,Z1479⟩,⟨(R u113 Z2535 113),(R (R Z5716 u96 96) u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,Z6562,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z6833,(R u65 Z31 65)⟩,⟨(R u79 Z752 79),(R Z4534 u96 96),Z7794,(R u79 Z752 79)⟩,⟨Z1828,Z5159,Z1828,Z1828⟩,⟨(R u86 Z2789 86),Z5911,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R Z7031 u46 46),(R u65 Z227 65)⟩,⟨Z1038,(R (R Z4758 u72 72) u100 100),Z1038,Z1038⟩,⟨Z2083,(R (R Z5503 u87 87) u120 120),Z2083,Z2083⟩,⟨Z3089,Z6122,Z3089,Z3089⟩⟩,⟨⟨Z471,(R Z4068 u90 90),Z7224,Z471⟩,⟨Z1344,(R Z4894 u72 72),Z1344,Z1344⟩,⟨Z2388,(R (R Z5585 u90 90) u120 120),Z2388,Z2388⟩,⟨(R u127 Z3249 127),Z6402,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4358 u87 87) u120 120),Z7586,(R u15 Z634 15)⟩,⟨Z1507,Z5023,Z1507,Z1507⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R Z5747 u96 96) u120 120),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3460,Z6622,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,Z6884,(R u65 Z65 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4578 u100 100) u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1906,Z5192,Z1906,Z1906⟩,⟨(R (R Z2882 u24 24) u40 40),Z5983,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z281 86),Z3878,Z7070,(R u86 Z281 86)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z4811 u72 72) u87 87),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),(R (R Z5522 u90 90) u100 100),(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58)⟩,⟨(R u63 Z3125 63),Z6174,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4112 u120 120),Z7249,(R u15 Z518 15)⟩,⟨Z1392,(R Z4954 u87 87),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5616 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z6455,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z683,(R (R Z4384 u90 90) u100 100),Z7643,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5055 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),(R Z5766 u100 100),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,Z6719,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,Z6936,(R u65 Z116 65)⟩,⟨(R u86 (R u84 Z902 84) 86),(R Z4682 u120 120),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u104 Z1953 104),(R Z5441 u87 87),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2955 113),Z6031,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3958,Z7116,(R u79 Z341 79)⟩,⟨Z1242,(R (R Z4835 u72 72) u120 120),Z1242,Z1242⟩,⟨(R u108 Z2275 108),(R (R Z5540 u90 90) u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3175,Z6223,Z3175,Z3175⟩⟩,⟨⟨Z567,Z4158,Z7332,Z567⟩,⟨(R u84 Z1428 84),(R Z4975 u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2514 49),(R Z5671 u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R Z6518 u46 46),Z3326,Z3326⟩⟩,⟨⟨Z712,(R Z4417 u90 90),(R Z7683 u46 46),Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5106 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2688 84),Z5792,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3563,Z6745,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z6816,(R u65 Z19 65)⟩,⟨(R u15 Z737 15),(R Z4502 u120 120),Z7739,(R u15 Z737 15)⟩,⟨Z1788,(R Z5139 u96 96),Z1788,Z1788⟩,⟨Z2755,(R Z5835 u120 120),Z2755,Z2755⟩⟩,⟨⟨(R u84 Z181 84),Z3800,Z6992,(R u84 Z181 84)⟩,⟨(R u84 Z1006 84),(R Z4742 u72 72),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2007 104),(R (R Z5465 u87 87) u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3045 127),(R Z6086 u46 46),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4028 u72 72),(R Z7168 u46 46),(R u65 Z440 65)⟩,⟨Z1294,(R (R Z4866 u72 72) u100 100),Z1294,Z1294⟩,⟨Z2339,(R Z5565 u90 90),Z2339,Z2339⟩,⟨Z3227,Z6303,Z3227,Z3227⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4331 u87 87) u100 100),Z7458,(R u108 Z607 108)⟩,⟨Z1491,(R (R Z5009 u96 96) u120 120),Z1491,Z1491⟩,⟨(R u113 Z2540 113),(R Z5723 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,Z6579,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,Z6842,(R u1 Z36 1)⟩,⟨(R u15 Z760 15),(R (R Z4542 u96 96) u120 120),Z7815,(R u15 Z760 15)⟩,⟨Z1874,Z5163,Z1874,Z1874⟩,⟨(R Z2800 u120 120),Z5955,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3860,Z7040,(R u65 Z238 65)⟩,⟨(R u86 Z1058 86),(R Z4766 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2093 42),(R (R Z5507 u87 87) u120 120),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6131,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4079 u96 96),Z7229,(R u42 Z478 42)⟩,⟨Z1351,(R (R Z4902 u72 72) u120 120),Z1351,Z1351⟩,⟨(R Z2395 u106 106),Z5589,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3254 127),Z6411,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4370 u90 90),Z7594,(R u79 Z647 79)⟩,⟨Z1516,Z5027,Z1516,Z1516⟩,⟨(R u113 Z2577 113),(R (R Z5751 u96 96) u120 120),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3467,Z6663,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3704,Z6893,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4588 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1920,(R (R (R Z5421 u87 87) u90 90) u100 100),Z1920,Z1920⟩,⟨Z2912,Z5994,Z2912,Z2912⟩⟩,⟨⟨Z291,Z3884,Z7098,Z291⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2189,(R Z5527 u90 90),Z2189,Z2189⟩,⟨(R u63 Z3136 63),Z6194,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4134 u90 90),Z7255,(R u15 Z531 15)⟩,⟨Z1397,(R Z4958 u87 87),Z1397,Z1397⟩,⟨(R (R Z2477 u44 44) u46 46),Z5643,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3274 63),Z6470,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4400 u90 90),Z7649,(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5091 u87 87) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R Z5778 u100 100),Z2645,Z2645⟩,⟨Z3524,Z6725,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z6961,(R u65 Z127 65)⟩,⟨Z935,(R Z4698 u120 120),Z935,Z935⟩,⟨Z1960,(R Z5446 u87 87),Z1960,Z1960⟩,⟨(R u122 Z3002 122),Z6039,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z364,(R Z3976 u72 72),(R Z7124 u46 46),Z364⟩,⟨Z1254,(R Z4845 u72 72),Z1254,Z1254⟩,⟨(R u108 (R (R Z2290 u100 100) u106 106) 108),(R (R Z5545 u90 90) u100 100),(R u108 (R (R Z2290 u100 100) u106 106) 108),(R u108 (R (R Z2290 u100 100) u106 106) 108)⟩,⟨(R Z3199 u58 58),Z6242,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z579,Z4176,Z7350,Z579⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z4980 u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2522 49),Z5681,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3341,Z6526,Z3341,Z3341⟩⟩,⟨⟨Z717,Z4424,(R Z7693 u46 46),Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5111 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),Z5805,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3578,Z6754,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,Z6821,(R u65 Z23 65)⟩,⟨(R u79 Z743 79),(R (R Z4515 u96 96) u100 100),Z7756,(R u79 Z743 79)⟩,⟨Z1809,(R Z5147 u96 96),Z1809,Z1809⟩,⟨Z2767,(R Z5863 u120 120),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z199 1),Z3816,Z6998,(R u1 Z199 1)⟩,⟨(R u84 Z1012 84),(R Z4747 u72 72),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2022,(R Z5477 u87 87),Z2022,Z2022⟩,⟨(R u127 Z3056 127),Z6094,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4036 u72 72),Z7178,(R u65 Z449 65)⟩,⟨Z1302,(R (R Z4873 u72 72) u120 120),Z1302,Z1302⟩,⟨Z2345,(R Z5576 u90 90),Z2345,Z2345⟩,⟨(R u63 Z3235 63),Z6314,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z612,(R Z4338 u87 87),Z7567,Z612⟩,⟨Z1496,(R Z5013 u100 100),Z1496,Z1496⟩,⟨(R u49 Z2545 49),(R (R Z5729 u96 96) u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,Z6591,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,Z6850,(R u1 Z40 1)⟩,⟨(R u15 Z764 15),(R Z4547 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1893,Z5178,Z1893,Z1893⟩,⟨(R u63 Z2815 63),Z5963,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,Z3864,Z7044,Z249⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4801 u72 72) u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2122,(R (R Z5511 u90 90) u100 100),Z2122,Z2122⟩,⟨(R u108 Z3105 108),(R Z6154 u46 46),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z506 u90 90),Z4086,Z7236,(R Z506 u90 90)⟩,⟨Z1364,(R Z4910 u96 96),Z1364,Z1364⟩,⟨(R Z2400 u106 106),(R Z5599 u96 96),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3260 127),(R Z6434 u46 46),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4375 u90 90),Z7630,(R u79 Z658 79)⟩,⟨(R Z1526 u22 22),Z5032,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2598 49),(R Z5756 u100 100),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R Z6691 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3712,Z6905,Z88⟩,⟨(R u113 (R u65 Z856 65) 113),Z4630,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1930,(R (R Z5426 u87 87) u90 90),Z1930,Z1930⟩,⟨(R u49 Z2930 49),Z6007,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,Z3898,Z7105,Z300⟩,⟨Z1142,(R (R Z4820 u72 72) u90 90),Z1142,Z1142⟩,⟨(R u108 Z2217 108),(R Z5531 u90 90),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3152 127),Z6199,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4145 u96 96),(R Z7279 u46 46),(R u79 Z545 79)⟩,⟨Z1404,(R Z4965 u87 87),Z1404,Z1404⟩,⟨(R u108 Z2493 108),(R (R Z5653 u96 96) u100 100),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6483,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z703,(R Z4408 u90 90),Z7657,Z703⟩,⟨(R Z1628 u24 24),(R Z5098 u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2658,(R (R Z5783 u100 100) u120 120),Z2658,Z2658⟩,⟨Z3540,Z6731,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z6971,Z139⟩,⟨(R Z941 u20 20),(R Z4712 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1964 104),(R Z5452 u87 87),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),Z6054,(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z3992 u72 72) u87 87),Z7129,(R (R Z378 u24 24) u40 40)⟩,⟨Z1260,(R (R Z4850 u72 72) u96 96),Z1260,Z1260⟩,⟨Z2295,(R (R Z5549 u90 90) u100 100),Z2295,Z2295⟩,⟨(R (R Z3203 u46 46) u58 58),Z6255,(R (R Z3203 u46 46) u58 58),(R (R Z3203 u46 46) u58 58)⟩⟩,⟨⟨(R Z589 u44 44),Z4186,Z7375,(R Z589 u44 44)⟩,⟨Z1455,Z4987,Z1455,Z1455⟩,⟨(R u113 Z2527 113),Z5707,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,Z6538,Z3359,Z3359⟩⟩,⟨⟨Z721,Z4448,Z7702,Z721⟩,⟨(R u42 Z1727 42),Z5115,(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u49 Z2719 49),Z5812,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3586,Z6761,Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3601,Z6784,(R u1 Z6 1)⟩,⟨(R u15 Z728 15),(R Z4460 u120 120),Z7720,(R u15 Z728 15)⟩,⟨(R Z1761 u100 100),(R Z5128 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2738 113),Z5824,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z154,Z3769,Z6980,Z154⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4733 u72 72),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1977,(R (R Z5458 u87 87) u96 96),Z1977,Z1977⟩,⟨(R u63 Z3023 63),Z6063,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4000 u72 72),Z7139,(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2326,(R (R Z5556 u90 90) u120 120),Z2326,Z2326⟩,⟨(R u122 Z3214 122),(R Z6278 u46 46),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4322 u87 87),(R Z7430 u46 46),(R u108 Z595 108)⟩,⟨Z1470,Z5000,Z1470,Z1470⟩,⟨(R u113 Z2532 113),(R (R Z5713 u96 96) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,(R Z6555 u46 46),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,Z6829,(R u65 Z28 65)⟩,⟨(R u79 Z749 79),(R Z4524 u96 96),Z7774,(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R (R Z5154 u100 100) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2778 u22 22),Z5887,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,Z7014,(R u65 Z221 65)⟩,⟨(R u84 Z1020 84),(R (R Z4754 u72 72) u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z5495 u87 87),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨Z3068,Z6110,Z3068,Z3068⟩⟩,⟨⟨(R u42 Z463 42),(R Z4062 u87 87),Z7216,(R u42 Z463 42)⟩,⟨(R Z1314 u58 58),(R (R Z4891 u72 72) u120 120),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2382,(R Z5582 u90 90),Z2382,Z2382⟩,⟨(R u63 Z3242 63),Z6338,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4354 u87 87),Z7578,(R u15 Z622 15)⟩,⟨Z1503,(R Z5019 u100 100),Z1503,Z1503⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z5742 u96 96),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3455,(R Z6615 u46 46),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R Z6878 u46 46),(R u1 Z45 1)⟩,⟨(R u79 Z785 79),(R Z4568 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1900,Z5189,Z1900,Z1900⟩,⟨Z2860,Z5978,Z2860,Z2860⟩⟩,⟨⟨(R Z271 u22 22),Z3875,Z7057,(R Z271 u22 22)⟩,⟨(R u86 Z1111 86),(R (R Z4807 u72 72) u87 87),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2134 u106 106),(R Z5519 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3114 108),Z6163,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4104,Z7245,(R (R Z511 u90 90) u106 106)⟩,⟨Z1388,Z4919,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5607 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),Z6450,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z676,(R (R Z4380 u90 90) u96 96),(R Z7639 u46 46),Z676⟩,⟨(R (R Z1549 u90 90) u96 96),Z5052,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2622 113),(R Z5762 u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,Z6713,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,Z6921,(R u1 Z102 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4646,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5432 u87 87) u96 96),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6022,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3934 u100 100),Z7112,(R u15 Z314 15)⟩,⟨Z1235,(R (R Z4825 u72 72) u90 90),Z1235,Z1235⟩,⟨Z2230,(R (R Z5537 u90 90) u96 96),Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R Z6218 u46 46),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4152 u100 100),Z7296,(R u79 Z557 79)⟩,⟨(R Z1418 u20 20),(R Z4970 u90 90),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2509 49),(R Z5662 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,Z6502,Z3321,Z3321⟩⟩,⟨⟨Z708,(R Z4414 u90 90),(R Z7674 u46 46),Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5103 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2671 u20 20),(R Z5788 u100 100),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3557,Z6739,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z6808,(R u1 Z12 1)⟩,⟨(R u15 Z733 15),Z4482,Z7733,(R u15 Z733 15)⟩,⟨Z1770,Z5136,Z1770,Z1770⟩,⟨(R u113 Z2745 113),Z5828,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3794,(R Z6988 u46 46),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4739 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2002 u40 40),(R (R Z5462 u87 87) u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3031 63),Z6071,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4012 u72 72) u100 100),Z7150,(R u1 Z426 1)⟩,⟨Z1290,(R (R Z4860 u72 72) u100 100),Z1290,Z1290⟩,⟨Z2330,(R Z5562 u90 90),Z2330,Z2330⟩,⟨(R u122 Z3220 122),Z6287,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z603,(R (R Z4327 u87 87) u96 96),Z7444,Z603⟩,⟨Z1480,(R Z5004 u96 96),Z1480,Z1480⟩,⟨(R u113 Z2536 113),(R Z5719 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,Z6563,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R Z6835 u46 46),(R u65 Z32 65)⟩,⟨(R u79 Z754 79),(R Z4536 u96 96),Z7806,(R u79 Z754 79)⟩,⟨Z1834,Z5160,Z1834,Z1834⟩,⟨(R u86 Z2797 86),Z5915,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R Z7032 u46 46),(R u65 Z232 65)⟩,⟨(R Z1046 u22 22),(R Z4759 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2084 42),(R Z5504 u87 87),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z3092 u44 44) u58 58),Z6126,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u42 Z472 42),Z4076,Z7225,(R u42 Z472 42)⟩,⟨Z1345,(R Z4899 u72 72),Z1345,Z1345⟩,⟨Z2389,(R Z5586 u90 90),Z2389,Z2389⟩,⟨(R u127 Z3250 127),Z6403,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z643,(R (R Z4360 u87 87) u120 120),Z7588,Z643⟩,⟨Z1510,Z5024,Z1510,Z1510⟩,⟨(R u113 Z2573 113),(R Z5748 u96 96),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3462,Z6623,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3699,Z6889,(R u65 Z66 65)⟩,⟨Z811,(R (R Z4580 u100 100) u120 120),Z811,Z811⟩,⟨Z1911,(R (R Z5418 u87 87) u90 90),Z1911,Z1911⟩,⟨(R (R Z2883 u24 24) u40 40),Z5986,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z282,Z3879,Z7071,Z282⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z4812 u72 72) u87 87),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R (R (R u42 Z2158 42) u44 44) u46 46),(R Z5523 u90 90),(R (R (R u42 Z2158 42) u44 44) u46 46),(R (R (R u42 Z2158 42) u44 44) u46 46)⟩,⟨(R u63 Z3126 63),Z6182,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4113,Z7251,(R u15 Z519 15)⟩,⟨Z1393,(R (R Z4955 u87 87) u96 96),Z1393,Z1393⟩,⟨Z2454,Z5619,Z2454,Z2454⟩,⟨(R u63 Z3271 63),Z6458,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z688,(R Z4386 u90 90),Z7644,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5056,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R Z5774 u100 100),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,Z6720,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z6944,(R u65 Z117 65)⟩,⟨(R u86 (R u84 Z903 84) 86),(R Z4684 u120 120),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u104 Z1954 104),(R (R Z5443 u87 87) u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2956 113),Z6034,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3973 u72 72),Z7118,(R u79 Z344 79)⟩,⟨Z1247,(R Z4836 u72 72),Z1247,Z1247⟩,⟨(R u108 Z2278 108),(R (R Z5541 u90 90) u96 96),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3177,Z6226,Z3177,Z3177⟩⟩,⟨⟨Z568,Z4170,Z7333,Z568⟩,⟨(R u84 Z1429 84),(R (R Z4976 u90 90) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2515 49),Z5674,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R Z6519 u46 46),Z3327,Z3327⟩⟩,⟨⟨Z713,(R Z4418 u90 90),Z7685,Z713⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5107 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2694 u100 100) u120 120),Z5802,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3566,Z6746,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z6818,(R u65 Z20 65)⟩,⟨(R u15 Z739 15),Z4506,(R Z7744 u46 46),(R u15 Z739 15)⟩,⟨Z1789,(R Z5144 u96 96),Z1789,Z1789⟩,⟨Z2756,Z5853,Z2756,Z2756⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3810,Z6993,(R (R Z189 u72 72) u100 100)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4743 u72 72),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2009 104),(R (R Z5469 u87 87) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3049 127),(R Z6087 u46 46),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4030 u72 72),Z7170,(R u65 Z441 65)⟩,⟨Z1296,(R (R Z4867 u72 72) u100 100),Z1296,Z1296⟩,⟨Z2342,(R Z5573 u90 90),Z2342,Z2342⟩,⟨(R u63 Z3232 63),Z6306,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4332 u87 87) u100 100),(R Z7464 u46 46),(R u108 Z609 108)⟩,⟨Z1492,(R Z5010 u96 96),Z1492,Z1492⟩,⟨Z2541,(R Z5724 u96 96),Z2541,Z2541⟩,⟨Z3418,(R Z6586 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R Z6844 u46 46),(R u1 Z37 1)⟩,⟨(R u15 Z761 15),(R (R Z4544 u96 96) u120 120),(R Z7837 u46 46),(R u15 Z761 15)⟩,⟨Z1885,Z5164,Z1885,Z1885⟩,⟨Z2806,Z5958,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3861,Z7041,(R u65 Z239 65)⟩,⟨(R Z1075 u87 87),(R Z4767 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2096,(R Z5508 u87 87),Z2096,Z2096⟩,⟨(R Z3096 u44 44),Z6135,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z480,(R Z4080 u96 96),Z7232,Z480⟩,⟨Z1355,(R Z4906 u87 87),Z1355,Z1355⟩,⟨(R Z2396 u106 106),(R Z5595 u120 120),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3256 127),Z6414,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4371 u90 90),Z7595,(R u79 Z648 79)⟩,⟨Z1519,Z5028,Z1519,Z1519⟩,⟨Z2594,(R Z5752 u96 96),Z2594,Z2594⟩,⟨Z3488,Z6666,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,(R Z6897 u46 46),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4604,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1922,(R (R Z5422 u87 87) u90 90),Z1922,Z1922⟩,⟨(R u49 Z2926 49),Z5998,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3885,Z7099,(R u86 Z292 86)⟩,⟨(R u86 Z1119 86),(R (R (R Z4816 u72 72) u90 90) u100 100),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2211 u44 44),(R Z5528 u90 90),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3137 63),Z6195,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4136 u90 90),(R Z7261 u46 46),(R u79 Z539 79)⟩,⟨Z1398,(R Z4962 u87 87),Z1398,Z1398⟩,⟨(R (R Z2478 u40 40) u46 46),Z5648,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3291 127),(R Z6478 u46 46),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4402 u90 90),Z7650,(R Z696 u46 46)⟩,⟨Z1618,(R (R Z5092 u87 87) u100 100),Z1618,Z1618⟩,⟨Z2647,(R Z5779 u100 100),Z2647,Z2647⟩,⟨Z3525,(R Z6727 u46 46),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z6963,(R u65 Z128 65)⟩,⟨(R Z938 u20 20),(R Z4700 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1961 104),(R Z5448 u87 87),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6042,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R Z375 u40 40),(R Z3978 u72 72),Z7125,(R Z375 u40 40)⟩,⟨Z1256,(R Z4847 u72 72),Z1256,Z1256⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5546 u90 90) u100 100),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R (R Z3200 u46 46) u58 58),Z6246,(R (R Z3200 u46 46) u58 58),(R (R Z3200 u46 46) u58 58)⟩⟩,⟨⟨Z582,(R Z4178 u120 120),Z7351,Z582⟩,⟨Z1447,(R Z4981 u100 100),Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z5704,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,Z6527,Z3351,Z3351⟩⟩,⟨⟨Z718,(R Z4426 u96 96),Z7694,Z718⟩,⟨Z1712,(R (R Z5112 u90 90) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z5806,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3581,Z6755,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z6823,(R u65 Z24 65)⟩,⟨(R u79 Z744 79),(R (R Z4516 u96 96) u100 100),Z7757,(R u79 Z744 79)⟩,⟨Z1810,(R Z5148 u100 100),Z1810,Z1810⟩,⟨Z2774,Z5864,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z200 1),Z3817,Z6999,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4748 u72 72) u120 120),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2029,(R Z5479 u87 87),Z2029,Z2029⟩,⟨(R u127 Z3057 127),Z6095,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4038 u72 72) u120 120),Z7190,(R u65 Z450 65)⟩,⟨Z1305,(R Z4877 u72 72),Z1305,Z1305⟩,⟨Z2347,(R Z5577 u90 90),Z2347,Z2347⟩,⟨(R u63 Z3237 63),Z6318,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R Z4339 u87 87),Z7568,Z618⟩,⟨Z1497,(R Z5015 u100 100),Z1497,Z1497⟩,⟨(R u49 Z2547 49),(R Z5730 u96 96),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,Z6594,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R Z6852 u46 46),(R u1 Z41 1)⟩,⟨(R u15 Z765 15),(R Z4549 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1894,Z5179,Z1894,Z1894⟩,⟨(R u63 Z2826 63),Z5966,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z258,Z3866,(R Z7049 u46 46),Z258⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2128,(R Z5512 u90 90),Z2128,Z2128⟩,⟨(R u108 Z3107 108),(R Z6155 u46 46),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z507 u106 106),Z4088,Z7238,(R Z507 u106 106)⟩,⟨Z1370,(R Z4911 u100 100),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5600 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6435 u46 46),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4376 u90 90),Z7633,(R u79 Z659 79)⟩,⟨(R u86 Z1534 86),(R Z5033 u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2608 49),(R Z5757 u100 100),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3495,(R Z6694 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,Z6907,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4632,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1931,(R (R Z5427 u87 87) u90 90),Z1931,Z1931⟩,⟨(R u49 Z2932 49),(R Z6014 u46 46),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3915 u87 87),Z7107,(R u15 Z302 15)⟩,⟨(R Z1150 u24 24),(R (R Z4821 u72 72) u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2218 108),(R (R (R Z5532 u90 90) u96 96) u100 100),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3153 127),Z6202,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4146 u96 96),(R Z7287 u46 46),(R u79 Z550 79)⟩,⟨Z1406,(R Z4966 u90 90),Z1406,Z1406⟩,⟨(R u104 Z2494 104),(R Z5654 u96 96),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3317,Z6486,Z3317,Z3317⟩⟩,⟨⟨Z704,(R (R Z4410 u90 90) u120 120),Z7658,Z704⟩,⟨Z1629,(R (R Z5099 u87 87) u120 120),Z1629,Z1629⟩,⟨Z2659,(R Z5784 u100 100),Z2659,Z2659⟩,⟨Z3542,Z6735,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z6972,Z141⟩,⟨(R u84 Z951 84),Z4714,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z1965 104),(R Z5453 u87 87),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),Z6055,(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z3994 u72 72) u90 90),Z7131,(R (R Z379 u24 24) u40 40)⟩,⟨Z1273,(R (R Z4851 u72 72) u96 96),Z1273,Z1273⟩,⟨Z2314,(R (R Z5550 u90 90) u100 100),Z2314,Z2314⟩,⟨(R u122 Z3208 122),Z6258,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4314 u87 87) u90 90),Z7411,(R Z590 u44 44)⟩,⟨Z1456,(R Z4988 u120 120),Z1456,Z1456⟩,⟨(R u113 Z2528 113),(R (R Z5708 u96 96) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,Z6539,Z3372,Z3372⟩⟩,⟨⟨Z722,Z4452,(R Z7708 u46 46),Z722⟩,⟨(R u42 Z1730 42),(R Z5116 u96 96),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2727 113),Z5813,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,Z6767,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35283 ok35283)
