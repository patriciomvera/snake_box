import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s36981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 74770012209160) (lf 57349)) (node (lf 12953329817) (lf 1116999921649516590) (lf 114354578391082) (lf 12953329817)) (node (lf 15637979273) (lf 963853888913047576) (lf 15637979273) (lf 15637979273)) (node (lf 13282196226605860044840) (lf 1117024657037197396) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11342520453) (lf 3424599) (lf 1098969576328445964) (lf 11342520453)) (node (lf 10994736881380318601250) (lf 117658683621460) (lf 8560172056890246201400) (lf 10994736881380318601250)) (node (lf 16174948559) (lf 1116978477548601372) (lf 16174948559) (lf 16174948559)) (node (lf 7852679219) (lf 122608834625548) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 138551552344099) (lf 801722100888240148) (lf 12013756563)) (node (lf 101717107957911) (lf 756683907872915472) (lf 101717107957911) (lf 101717107957911)) (node (lf 104575551798932480008470554) (lf 7084369475098456277038) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905641238713) (lf 127556167467044) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550643867) (lf 878301993364799516) (lf 114354578391076) (lf 12550643867)) (node (lf 2072769) (lf 9150666003643397701648) (lf 2072769) (lf 2072769)) (node (lf 15101304993) (lf 9150449853951027707962) (lf 15101304993) (lf 15101304993)) (node (lf 8658067553) (lf 909834883244310596) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3424565) (lf 1044909887320358920) (lf 1335443)) (node (lf 56628540203047) (lf 1116999922186387510) (lf 1098976173398310960) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 9298239960631389061144) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 105013293342740) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887580933094851559428) (lf 3539297) (lf 990893079265738764) (lf 9887580933094851559428)) (node (lf 35737416622097) (lf 1008926174237950042) (lf 8117459212916736180292) (lf 35737416622097)) (node (lf 102158438020455122562727954) (lf 7084333443002902364200) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329415253) (lf 105013292957716) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 702645114753925252) (lf 927848735286345744) (lf 7305739396888977145876) (lf 702645114753925252)) (node (lf 35737953558553) (lf 6863008529720864587792) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 9150449847353957941294) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 1099000915765919782) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361557) (lf 1080953531236483100) (lf 909834881834975268) (lf 10537361557)) (node (lf 11806492703664705568800) (lf 6420223625954293252120) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876131) (lf 8855365002464456196160) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 936857586962661446) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 8560226073697495678984) (lf 13221666949)) (node (lf 1384489) (lf 1135014320964337722) (lf 945866977925742640) (lf 1384489)) (node (lf 44535523139655) (lf 7600842270470639566876) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 74773166424072) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3178869) (lf 1098989367538040844) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 1135043456478969976) (lf 9003002007648207601732) (lf 133603213631667)) (node (lf 64327135158293) (lf 8264979106917989695528) (lf 64327135158293) (lf 64327135158293)) (node (lf 138555110105316) (lf 990873288258060308) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14429642887) (lf 878287699444989976) (lf 9002902902068126203924) (lf 14429642887)) (node (lf 106115288719513) (lf 7600923328666862616592) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321693) (lf 9150593962542034059310) (lf 6510321693) (lf 6510321693)) (node (lf 17249050845) (lf 127556167467056) (lf 17249050845) (lf 17249050845))) (node (node (lf 778263) (lf 107213658685480) (lf 990907372917112868) (lf 778263)) (node (lf 6778691653) (lf 8043564126041450856472) (lf 6778691653) (lf 6778691653)) (node (lf 7852564549) (lf 9298140903429819285568) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 1099000918181838922) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 91262015537164) (lf 11208417415)) (node (lf 57727112224777) (lf 1116999922857476160) (lf 9002893911361545863218) (lf 57727112224777)) (node (lf 8781650092566125297806) (lf 9297996768450533867548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084153425) (lf 1099000913752653832) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 936836693155233928) (lf 3506557) (lf 891794094777729044) (lf 936836693155233928)) (node (lf 7852204053) (lf 6420169578360718196752) (lf 8560235117180634153034) (lf 7852204053)) (node (lf 1843415) (lf 1008898681950863400) (lf 1843415) (lf 1843415)) (node (lf 9150697582724241866934) (lf 107764957872164) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805780629) (lf 981891931351760920) (lf 801731996492808228) (lf 10805780629)) (node (lf 67623924949035) (lf 981863889644453904) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 1116992771199762486) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 882810542673657912) (lf 2105591) (lf 2105591))) (node (node (lf 1318945) (lf 878304193596047406) (lf 7305739406784581795878) (lf 1318945)) (node (lf 127008023109831) (lf 8264979098121896673304) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 8265123242996786741326) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 1099005867393450088) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 990866690986508296) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 864791194952532022) (lf 882806686598234154) (lf 15101075617)) (node (lf 1908873) (lf 1116976278525345816) (lf 1908873) (lf 1908873)) (node (lf 132506789404841) (lf 8855446079352376918102) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11342651529) (lf 3391835) (lf 107756703318028) (lf 11342651529)) (node (lf 26941189349415) (lf 123158389325908) (lf 7674755362948341383224) (lf 26941189349415)) (node (lf 132505178595473) (lf 8265123215508996046876) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846332147) (lf 115455096930316) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 878287698908119056) (lf 936830091722620948) (lf 1220629)) (node (lf 135801968418983) (lf 8855193839290336739344) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 9150404811357684154414) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018041) (lf 860285396503117862) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550627467) (lf 878307490923020316) (lf 134148203610148) (lf 12550627467)) (node (lf 1564735) (lf 6420169582758764707864) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005126304) (lf 1080966172667183162) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658034753) (lf 945863680263340100) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3424567) (lf 7231952413996934955016) (lf 872488965)) (node (lf 100617059377319) (lf 927843788759089210) (lf 1044936275599491120) (lf 100617059377319)) (node (lf 6241787979) (lf 6862945485923151052828) (lf 6241787979) (lf 6241787979)) (node (lf 16040943819) (lf 105015709261880) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723147) (lf 3342691) (lf 936856480001851404) (lf 5301723147)) (node (lf 62126769446953) (lf 1117012567442522202) (lf 7748542345840383574084) (lf 62126769446953)) (node (lf 133605092909203) (lf 8855220874082240544808) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121131109) (lf 882810540257738772) (lf 8121131109) (lf 8121131109))) (node (node (lf 85772108734596) (lf 963877532305375248) (lf 8117396136133673811988) (lf 85772108734596)) (node (lf 66524279136281) (lf 7896026197850478526480) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 9150512897748741242926) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 105015306240048) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682645) (lf 1134996726765027356) (lf 1044942872669356068) (lf 121506840682645)) (node (lf 17248559289) (lf 7600815246673852039192) (lf 17248559289) (lf 17248559289)) (node (lf 1892515) (lf 981890277923520576) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 1004423676470984774) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 9003001974662858768392) (lf 1543577607)) (node (lf 57727112241189) (lf 107215269298240) (lf 990906273405468720) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 8855220867485170778140) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 882810539452432392) (lf 16175194347) (lf 16175194347))) (node (node (lf 26939175837705) (lf 3408249) (lf 1098992666072973324) (lf 26939175837705)) (node (lf 1089973376620322978) (lf 6420151563962208682000) (lf 7748569368537659473990) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 864783493069537320) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 1098983322371915796) (lf 8121147479) (lf 8121147479))) (node (node (lf 13745439023113) (lf 878297595049787416) (lf 9002920916466635718676) (lf 13745439023113)) (node (lf 136901614297241) (lf 8265006115321614434320) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718556701) (lf 9298276001523035996206) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549853) (lf 882803389875388466) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319055) (lf 981891932425502760) (lf 91262686674982) (lf 1319055)) (node (lf 1630279) (lf 9297942723055982067736) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 9150666030031676768320) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 1098992671106433104) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271623) (lf 3440975) (lf 107756703219724) (lf 13745036271623)) (node (lf 57728185999369) (lf 113262784577614) (lf 9002920932959310135346) (lf 57728185999369)) (node (lf 6510223439) (lf 8855301932278463594524) (lf 6510223439) (lf 6510223439)) (node (lf 13577380161132323209264) (lf 12818087948) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 114359947894920) (lf 3408255) (lf 990873288056274964) (lf 114359947894920)) (node (lf 1499191) (lf 7600761199080276983824) (lf 9003056054142271029322) (lf 1499191)) (node (lf 1761433) (lf 8265105207707556298792) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259515496) (lf 108858027065380) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10805780617) (lf 1080971123154092056) (lf 936839987327189028) (lf 10805780617)) (node (lf 11585104751532957909018) (lf 1134986279256752144) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843423) (lf 9150548930943806783542) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 1004411580903374904) (lf 2056439) (lf 2056439))) (node (node (lf 6509830173) (lf 927848737299611694) (lf 7453367402570055188518) (lf 6509830173)) (node (lf 15637995717) (lf 7600923333064909127704) (lf 15637995717) (lf 15637995717)) (node (lf 16577781927) (lf 9298239990318203011150) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 828737101985054728) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 6567788562548890320904) (lf 1335429)) (node (lf 319523) (lf 107214598209590) (lf 990902974870536234) (lf 319523)) (node (lf 7181295691) (lf 9150548914451132366872) (lf 7181295691) (lf 7181295691)) (node (lf 16712081641) (lf 8855446081551400173658) (lf 16712081641) (lf 16712081641))) (node (node (lf 5033385995) (lf 3539291) (lf 120952453464076) (lf 5033385995)) (node (lf 104465350049934) (lf 138551552344148) (lf 8560226100085774745656) (lf 104465350049934)) (node (lf 132506252353681) (lf 8855446047466539712540) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880243) (lf 127550328922124) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 878297594512916496) (lf 6789203541226405904404) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 6862972500923845558288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139035) (lf 8264979110216524578862) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615707) (lf 882796792805621798) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 963859940924637212) (lf 936846584397053988) (lf 1286173)) (node (lf 516143) (lf 7600761203478323494936) (lf 516143) (lf 516143)) (node (lf 942183) (lf 9150593969139103825978) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 1044942878508122180) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 8117396129536604045320) (lf 1409392645)) (node (lf 100617059360903) (lf 981891933633462330) (lf 936856480001851440) (lf 100617059360903)) (node (lf 6241738765) (lf 7895963154052764991516) (lf 6241738765) (lf 6241738765)) (node (lf 2072811) (lf 74773166129160) (lf 2072811) (lf 2072811))) (node (node (lf 9731956871) (lf 3342697) (lf 1098986069003108364) (lf 9731956871)) (node (lf 11216124835161333678120) (lf 1117015863829921888) (lf 7748569367438147846212) (lf 11216124835161333678120)) (node (lf 1089988771729391762) (lf 7084369471799921393704) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389332) (lf 1004411578487455764) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838675991) (lf 1008913528579162128) (lf 7453367392674450538516) (lf 5838675991)) (node (lf 3825541145) (lf 9297978747454954586128) (lf 3825541145) (lf 3825541145)) (node (lf 51133398294557) (lf 1116988373153251374) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227619420) (lf 107764957872176) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270363) (lf 819747502097350696) (lf 936859778536783908) (lf 270363)) (node (lf 581699) (lf 8855193843688383250456) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1135012667535818816) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 1098987168514957382) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 828743699054886924) (lf 2617434119)) (node (lf 31338833174537) (lf 981891934036115520) (lf 1098993765584617520) (lf 31338833174537)) (node (lf 114912858300559) (lf 819740899725983772) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943823) (lf 1004411577682149384) (lf 16040943823) (lf 16040943823))) (node (node (lf 26940249612297) (lf 3539321) (lf 1098999263142838284) (lf 26940249612297)) (node (lf 3825623077) (lf 7600743184681767469072) (lf 8560235114981610897478) (lf 3825623077)) (node (lf 65426781003847) (lf 9298023796645367906344) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 122606686879780) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330320810210796666888) (lf 878304192119652376) (lf 9002947938064399990804) (lf 10330320810210796666888)) (node (lf 136901614182553) (lf 927820693713305616) (lf 136901614182553) (lf 136901614182553)) (node (lf 139103053766813) (lf 8265006136212335362102) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 909832140035276850) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 1080971124227833896) (lf 909818389160394790) (lf 1269903)) (node (lf 12027664488512300269574) (lf 8264961083723387158552) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 981897974504915022) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 1044957723190165586) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740061028098481635332) (lf 3244369) (lf 127550328438796) (lf 9740061028098481635332)) (node (lf 128105521160329) (lf 1008919577168183374) (lf 9002956961756329164850) (lf 128105521160329)) (node (lf 53331750412305) (lf 8265069172313467502620) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161131920359472) (lf 105015306240012) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 5570207763) (lf 3539327) (lf 7231871355800711905300) (lf 5570207763)) (node (lf 65424633258007) (lf 8855139796094808195088) (lf 8560280156475442823248) (lf 65424633258007)) (node (lf 16711950489) (lf 9150566937645734903848) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710125199416) (lf 122609103093796) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1269787) (lf 1134996726496591896) (lf 97859890659364) (lf 1269787)) (node (lf 1126004372998078618) (lf 9298122862643030704144) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 9150666024534118629430) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 990896933730746424) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 963877534318641198) (lf 9002893904764476096550) (lf 4362346513)) (node (lf 1908935) (lf 8855301930079440338968) (lf 1908935) (lf 1908935)) (node (lf 66528037642343) (lf 1080981565829988436) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 666607514057605128) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 801715503818473480) (lf 1335431)) (node (lf 1466531) (lf 1008913531129298998) (lf 828760191729549360) (lf 1466531)) (node (lf 129207314800843) (lf 8855446045267516456984) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579048063144) (lf 9298240000213807661152) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 111061010333835) (lf 3440993) (lf 1098976173398310924) (lf 111061010333835)) (node (lf 1071961176664227982) (lf 1080981569252753494) (lf 8560280143281303289912) (lf 1071961176664227982)) (node (lf 63227757764691) (lf 9298239962830412316700) (lf 63227757764691) (lf 63227757764691)) (node (lf 9224480056519836713138) (lf 81370236092436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980732527781374738436) (lf 878304191582781456) (lf 7748434233061047418900) (lf 83418980732527781374738436)) (node (lf 3825655849) (lf 8264925050528321617936) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675210) (lf 864786791604420654) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 1004417077253636134) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164982626875818004) (lf 1008892084880695324) (lf 936849882931986468) (lf 10478164982626875818004)) (node (lf 1564847) (lf 8264843990133075312664) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 9298276008120105762874) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 1098986069003329604) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 8117450172732132589576) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 1080971125435793466) (lf 1098986069003108400) (lf 8486322024707362447522)) (node (lf 6241689613) (lf 9150341751067296202780) (lf 6241689613) (lf 6241689613)) (node (lf 2072805) (lf 1004384089891045384) (lf 2072805) (lf 2072805))) (node (node (lf 13892706443) (lf 3457393) (lf 936859778536783884) (lf 13892706443)) (node (lf 3959873587) (lf 1117024659922944112) (lf 8117513256112264724548) (lf 3959873587)) (node (lf 64327672045651) (lf 9297978760649094119464) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 936853735786283028) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429659287) (lf 1116999919636250640) (lf 8560172037099036901396) (lf 14429659287)) (node (lf 66524816023593) (lf 8264979093723850162192) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321749) (lf 8265123225404600696878) (lf 6510321749) (lf 6510321749)) (node (lf 16980599005) (lf 114362027737136) (lf 16980599005) (lf 16980599005))) (node (node (lf 221207) (lf 864783498371137576) (lf 945870276460675108) (lf 221207)) (node (lf 1630403) (lf 6862972505321892069400) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9150548936441364922432) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 990902975072010314) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 945837291111350284) (lf 11208302727)) (node (lf 26940786647049) (lf 1008913531800387648) (lf 7674674294856513683506) (lf 26940786647049)) (node (lf 131405532717199) (lf 9297978754052024352796) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 1004423672310235144) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849072140) (lf 3391869) (lf 81367081975828) (lf 82209907429036952849072140)) (node (lf 7852154917) (lf 8855121781696298680336) (lf 8117504252211544850506) (lf 7852154917)) (node (lf 16577650899) (lf 9150512894450206359592) (lf 16577650899) (lf 16577650899)) (node (lf 16577880247) (lf 105015306240036) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345582600) (lf 927848735823216664) (lf 8560280123490093989908) (lf 10330428900450345582600)) (node (lf 1116994424628641944) (lf 8855364976076177129488) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1135030266232520860) (lf 8265069186607118663734) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007711) (lf 1044940128856637490) (lf 1007711) (lf 1007711))) (node (node (lf 1826967) (lf 1135014319756378152) (lf 6789203551122010554406) (lf 1826967)) (node (lf 14430101703) (lf 7084387477402337886232) (lf 14430101703) (lf 14430101703)) (node (lf 7449927751) (lf 8043744299713359953998) (lf 7449927751) (lf 7449927751)) (node (lf 3490073) (lf 1098999268176199772) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11342520455) (lf 3424597) (lf 882796790993436684) (lf 11342520455)) (node (lf 1044936279962468488) (lf 1117005968225271886) (lf 7453367412465659838520) (lf 1044936279962468488)) (node (lf 7583965201) (lf 963856087936303132) (lf 7583965201) (lf 7583965201)) (node (lf 16175145169) (lf 107764957872140) (lf 16175145169) (lf 16175145169))) (node (node (lf 12013707411) (lf 107215269134371) (lf 882786895388819476) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 6715371526736136437776) (lf 9003002015344788996178) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 9150666016837537234984) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456441) (lf 122609640030244) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107389979) (lf 878294296783290396) (lf 101158828245028) (lf 6107389979)) (node (lf 1532061) (lf 9298140877041540218896) (lf 1532061) (lf 1532061)) (node (lf 106390194929471084095471648) (lf 864793388674187322) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 891820491177246788) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813393) (lf 1008913530592428078) (lf 8117504232420335550502) (lf 10805813393)) (node (lf 15638077637) (lf 7896134288639582126104) (lf 15638077637) (lf 15638077637)) (node (lf 13282196226605860044900) (lf 1135026961187029076) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227941) (lf 7748299118475156291592) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 801715503818375176) (lf 155653)) (node (lf 15100813465) (lf 1135002774548742190) (lf 828760191729549354) (lf 15100813465)) (node (lf 1908945) (lf 981868287690965016) (lf 1908945) (lf 1908945)) (node (lf 13282196226605860028456) (lf 1135039055815114836) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 92919001391241) (lf 3490135) (lf 101158828195852) (lf 92919001391241)) (node (lf 10994736874783047434250) (lf 117660831105108) (lf 9002893914660080746552) (lf 10994736874783047434250)) (node (lf 14027448465) (lf 1134992876326518812) (lf 14027448465) (lf 14027448465)) (node (lf 8255332435) (lf 111057050353676) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161240211) (lf 734170311808974864) (lf 828743699055116308) (lf 14161240211)) (node (lf 135802102669491) (lf 7895963147455695224848) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 819750795330633774) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114361) (lf 134153237332004) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698127515) (lf 837759151358033948) (lf 115454224236580) (lf 14698127515)) (node (lf 16980123805) (lf 9298239956233342550032) (lf 16980123805) (lf 16980123805)) (node (lf 17248821457) (lf 8265069188806141919290) (lf 17248821457) (lf 17248821457)) (node (lf 8658067521) (lf 1004413780731969604) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3506485) (lf 1098953083654111240) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 1135014320695902262) (lf 882806686598234160) (lf 88859811120685952419553314)) (node (lf 1053962173196812426) (lf 9298275989428408090648) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1958123) (lf 14965792804) (lf 1958123) (lf 1958123))) (node (node (lf 1171471) (lf 3162467) (lf 1044936275599491084) (lf 1171471)) (node (lf 62126769446959) (lf 1008926176385433690) (lf 8560181070686570725444) (lf 62126769446959)) (node (lf 102158438020456222074355730) (lf 7600842277067709333544) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 860285395295158292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85772108734610) (lf 89619862028304) (lf 7453313349478921994260) (lf 85772108734610)) (node (lf 66524816023607) (lf 7084369458605781860368) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 9298023799943902789678) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 107764957872170) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230805) (lf 1080971123422527516) (lf 936856480001851428) (lf 121506572230805)) (node (lf 11806492703664705503264) (lf 6715371531134182948888) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1925351) (lf 9150512907644345892928) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 945864779774967878) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 107762072748165) (lf 3473729) (lf 9002947931467330224136) (lf 107762072748165)) (node (lf 26940786663461) (lf 927847087293972544) (lf 990902974870536240) (lf 26940786663461)) (node (lf 61028197556295) (lf 783712102706954268) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960527) (lf 122604673695752) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 3277173) (lf 945870276460675084) (lf 1187857)) (node (lf 133602945163411) (lf 1135043458626453624) (lf 9003056050843736145988) (lf 133602945163411)) (node (lf 64327672045637) (lf 8855274917277769089064) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 1004423673115541524) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 756694357796782104) (lf 7674755343157132083220) (lf 14429905047)) (node (lf 136902151184567) (lf 864770298930003984) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057693) (lf 9298167915131978907694) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105597) (lf 134153237332016) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614215221262) (lf 963862690173468712) (lf 1098993765584617508) (lf 86441664369572614215221262)) (node (lf 5704818693) (lf 8264925054926368129048) (lf 5704818693) (lf 5704818693)) (node (lf 7852564517) (lf 8855446067257749012544) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 1004418179583852624) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3457357) (lf 3221520396) (lf 13355901063)) (node (lf 31339370061833) (lf 1135012670153392192) (lf 8117459203021131530290) (lf 31339370061833)) (node (lf 8781650092566125265038) (lf 7600923335263932383260) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084153393) (lf 105013292728332) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 114358941237384) (lf 3539325) (lf 909808493555646484) (lf 114358941237384)) (node (lf 7852040213) (lf 6715317483540607893520) (lf 9002956974950468698186) (lf 7852040213)) (node (lf 16711950551) (lf 1080956277062533160) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 107758515421220) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 1008895936929988632) (lf 828753594659684388) (lf 101715094446217)) (node (lf 67623924883483) (lf 1008885487811330064) (lf 67623924883483) (lf 67623924883483)) (node (lf 778331) (lf 8043744286519220420662) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 882806688410271800) (lf 2105583) (lf 2105583))) (node (node (lf 2214830105) (lf 864786796906020910) (lf 7674674288259443916838) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 8855274908481676066840) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 8855446074954330406990) (lf 16040911047) (lf 16040911047)) (node (lf 3440925) (lf 666607512983797768) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1044909887320260616) (lf 1106053)) (node (lf 8265006124671490523280) (lf 878307492667850806) (lf 1044936275599491114) (lf 8265006124671490523280)) (node (lf 1044949476048404616) (lf 1134990677303263256) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712016103) (lf 9150593984532266614870) (lf 16712016103) (lf 16712016103))) (node (node (lf 6198790635083801870468) (lf 3440987) (lf 111055640854540) (lf 6198790635083801870468)) (node (lf 91277957943850287122169870) (lf 131952334995540) (lf 8117477220718175928376) (lf 91277957943850287122169870)) (node (lf 16175079633) (lf 8855419025868775440412) (lf 16175079633) (lf 16175079633)) (node (lf 16443662547) (lf 122609640030220) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946329107) (lf 756694357259911184) (lf 945837291111579668) (lf 1946329107)) (node (lf 7010591510958326464662) (lf 9150341744470226436112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 9297978763947629002798) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712016057) (lf 1004400584578973734) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698111115) (lf 927831143905607708) (lf 828760191729549348) (lf 14698111115)) (node (lf 532543) (lf 6715317487938654404632) (lf 532543) (lf 532543)) (node (lf 843877) (lf 8265105217603160948794) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 1004418178778546244) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 7305739390291907379208) (lf 1409359877)) (node (lf 127005338443943) (lf 927848738104918074) (lf 1098979471933243440) (lf 127005338443943)) (node (lf 5436432397) (lf 7084306414808068325404) (lf 5436432397) (lf 5436432397)) (node (lf 16846250187) (lf 107764958093380) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723143) (lf 3178857) (lf 945863679390810124) (lf 5301723143)) (node (lf 62125695639569) (lf 1135026965952036954) (lf 8117477227315245695044) (lf 62125695639569)) (node (lf 133605361344659) (lf 9150368779262130241576) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121131093) (lf 882786897200971796) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237015) (lf 981874338628845584) (lf 8560117993903508357140) (lf 1237015)) (node (lf 4362543145) (lf 8264961079325340647440) (lf 4362543145) (lf 4362543145)) (node (lf 53332555816989) (lf 9298086850338686091310) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 122607492284464) (lf 2072701) (lf 2072701))) (node (node (lf 14832378013) (lf 1135014318951071772) (lf 1098986069003108388) (lf 14832378013)) (node (lf 1153027620231119008) (lf 756688305919426584) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990891) (lf 1008911876090396736) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 1044943972181205062) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 9003056017858387312648) (lf 2617319431)) (node (lf 31339370061863) (lf 963875884313002048) (lf 1044949469739221040) (lf 31339370061863)) (node (lf 100949364644900102929432590) (lf 9150368772665060474908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 882780300131205128) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361882121) (lf 3424633) (lf 990907372917112844) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 6715299469142098378768) (lf 8117504250012521594950) (lf 1089971177395601554)) (node (lf 12544308438262509879364) (lf 8265006128515753967656) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121147447) (lf 1098959680724262932) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 819744752580083736) (lf 7748569341049868779540) (lf 18143619751945)) (node (lf 106115288604825) (lf 8855301925681393827856) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389369885) (lf 7084387493895012302902) (lf 8389369885) (lf 8389369885)) (node (lf 2072797) (lf 1004410480989077554) (lf 2072797) (lf 2072797))) (node (node (lf 1564833) (lf 1008898686447255592) (lf 801731996492890150) (lf 1564833)) (node (lf 56630687948871) (lf 6863008534118911098904) (lf 56630687948871) (lf 56630687948871)) (node (lf 2007269) (lf 9298239982621621616704) (lf 2007269) (lf 2007269)) (node (lf 3490065) (lf 990907373118521426) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 111055640756236) (lf 22541666230281)) (node (lf 101716168335497) (lf 963883583041880142) (lf 8117504239017405317170) (lf 101716168335497)) (node (lf 7583965263) (lf 9150449837458353291292) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488242360368) (lf 6375637004) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1204243) (lf 3441023) (lf 1044916484390027284) (lf 1204243)) (node (lf 31339772796967) (lf 702640712344371216) (lf 8117513262709334491216) (lf 31339772796967)) (node (lf 16711868569) (lf 9150548923247225389096) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 122608834625572) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416458905) (lf 1116982327987077144) (lf 1044926379994693668) (lf 12416458905)) (node (lf 11585104751532957843482) (lf 8265105194513416765456) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827035) (lf 8265123229802647207990) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 936853738202202168) (lf 2056431) (lf 2056431))) (node (node (lf 2214797329) (lf 95668451049518) (lf 7674728331454972461094) (lf 2214797329)) (node (lf 13356277897) (lf 864774696976515096) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 9298276019115222040654) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 882780298318807048) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 6789149491433807593480) (lf 1597573)) (node (lf 352291) (lf 963877534855512118) (lf 990906273405468714) (lf 352291)) (node (lf 5302214667) (lf 9298122867041077215256) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803241) (lf 9150593986731289870426) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5033517067) (lf 3318163) (lf 127550328537100) (lf 5033517067)) (node (lf 130854635823270) (lf 981902379597906006) (lf 9002947957855609290808) (lf 130854635823270)) (node (lf 1080987069898670224) (lf 9150593952646429409308) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846315731) (lf 134153237331980) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677893637) (lf 819744752043212816) (lf 7231925398996240449556) (lf 1677893637)) (node (lf 9076653868811560468630) (lf 7084333429808762830864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 9150422825756193669166) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 1004410480183771174) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 963877533110681628) (lf 1044932977064558628) (lf 51129237020685)) (node (lf 1581247) (lf 702645110390882328) (lf 1581247) (lf 1581247)) (node (lf 843843) (lf 9298167921729048674362) (lf 843843) (lf 843843)) (node (lf 17249050865) (lf 1044942872669577284) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 8560117987306438590472) (lf 2483134469)) (node (lf 127005875364007) (lf 1008908582051905594) (lf 945863679390810160) (lf 127005875364007)) (node (lf 6241787973) (lf 8043537106642709839900) (lf 6241787973) (lf 6241787973)) (node (lf 16980517093) (lf 122604673400840) (lf 16980517093) (lf 16980517093))) (node (node (lf 11745239183) (lf 3285391) (lf 936857579513495564) (lf 11745239183)) (node (lf 11216124826914795094032) (lf 1117015865977405536) (lf 8117504248913009967172) (lf 11216124826914795094032)) (node (lf 1089990970752647314) (lf 819747496795750440) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028083) (lf 909832138022010900) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 1080953530431176720) (lf 7674728321559367811092) (lf 5838921751)) (node (lf 8120639529) (lf 7084387473004291375120) (lf 8120639529) (lf 8120639529)) (node (lf 8389369947) (lf 1135002771931168814) (lf 8389369947) (lf 8389369947)) (node (lf 1711438235534573660) (lf 107758515421232) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 270359) (lf 878301994170105896) (lf 990902974870536228) (lf 270359)) (node (lf 614467) (lf 9150341748868272947224) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 8043744292016778559552) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 1099000917913403462) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 882786895388639244) (lf 4765048839)) (node (lf 57728185999399) (lf 1008911876090232867) (lf 1044956066809086000) (lf 57728185999399)) (node (lf 131405666967695) (lf 8264961085922410414108) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943791) (lf 1004413776705437704) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398537) (lf 3187075) (lf 1099005860212703244) (lf 44533509398537)) (node (lf 3825623061) (lf 684626313834856464) (lf 8560280150977884684358) (lf 3825623061)) (node (lf 12618104422856248672278) (lf 927833887852838952) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 12818137124) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428900450345598996) (lf 864780748853870616) (lf 8117513229723985657876) (lf 10330428900450345598996)) (node (lf 864792845495894168) (lf 7896134284241535614992) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 139103322218653) (lf 8855301946572114755638) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 945860937054306354) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 1116985077504344104) (lf 936839987327270950) (lf 1564827)) (node (lf 12027736546106338197510) (lf 8855256894083166552088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986815079) (lf 1008919572671791182) (lf 7986815079) (lf 7986815079)) (node (lf 3408153) (lf 1099000918718709842) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740061028098951421956) (lf 3162451) (lf 134148203511820) (lf 9740061028098951421956)) (node (lf 101166412513416) (lf 1008919579315667022) (lf 9003001997752602951730) (lf 101166412513416)) (node (lf 62127843434513) (lf 8855364982673246896156) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194345) (lf 122607492284428) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570453523) (lf 107212047671312) (lf 7748380189865518874644) (lf 5570453523)) (node (lf 65424633159703) (lf 9150287701274697891856) (lf 9003002014245277368400) (lf 65424633159703)) (node (lf 2039961) (lf 8855446054063609479208) (lf 2039961) (lf 2039961)) (node (lf 16712130805) (lf 114362027737124) (lf 16712130805) (lf 16712130805))) (node (node (lf 1946378259) (lf 1134990677303123992) (lf 101158828195876) (lf 1946378259)) (node (lf 1581243) (lf 8265123208911926280208) (lf 1581243) (lf 1581243)) (node (lf 12987084341976450695248) (lf 9298239977124063477814) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1958111) (lf 1004423675531460664) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 981880387217866798) (lf 7674737338654227218470) (lf 6509830161)) (node (lf 1630345) (lf 9150449835259330035736) (lf 1630345) (lf 1630345)) (node (lf 62129454243881) (lf 1117010363385823316) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522847) (lf 6567707497755597504520) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 828737101985349640) (lf 1597575)) (node (lf 10773348921001831055364) (lf 1080963977066709046) (lf 882803388063301680) (lf 10773348921001831055364)) (node (lf 120410416439435) (lf 9150593950447406153752) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 9298276029010826690656) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 3473761) (lf 882806686598234124) (lf 15944059559947)) (node (lf 35737416622121) (lf 1080981571400237142) (lf 9003002001051137835064) (lf 35737416622121)) (node (lf 47834460741651) (lf 9298275991627431346204) (lf 47834460741651) (lf 47834460741651)) (node (lf 2007157) (lf 860278798225293332) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 864780748316999696) (lf 8560090972305744085012) (lf 86321931657363)) (node (lf 3825655833) (lf 8855220860888101011472) (lf 3825655833) (lf 3825655833)) (node (lf 8191345281055680184474) (lf 7896071250339426730030) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 1004418176765280294) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164982626875817996) (lf 1008895937198424092) (lf 990893079265738788) (lf 10478164982626875817996)) (node (lf 1581121) (lf 8855139800492854706200) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 927847081992372288) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 1099000917779185732) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 9002893888271801679880) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 1116994973108994106) (lf 936857579513495600) (lf 8486285992611741450374)) (node (lf 1495245659191197764) (lf 9297915703657241051164) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 138554573144292) (lf 105012487553032) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 11745222791) (lf 3482023) (lf 945866977925742604) (lf 11745222791)) (node (lf 3959840787) (lf 1117024662070427760) (lf 8560235113882099269700) (lf 3959840787)) (node (lf 51132995624981) (lf 7084387486198430908456) (lf 51132995624981) (lf 51132995624981)) (node (lf 138555110105330) (lf 1004417076045676564) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12282159251) (lf 1134996725959720976) (lf 9002893894868871446548) (lf 12282159251)) (node (lf 66524816023577) (lf 8855274904083629555728) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057749) (lf 9150566940944269787182) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072827) (lf 122609640030256) (lf 2072827) (lf 2072827))) (node (node (lf 221199) (lf 927833893154439208) (lf 990906273405468708) (lf 221199)) (node (lf 1663171) (lf 7084333434206809341976) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 8265123235300205346880) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 1004423676739420234) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 990873288056143884) (lf 13355786375)) (node (lf 57727649128485) (lf 1080969474624847936) (lf 8117396152626348228658) (lf 57727649128485)) (node (lf 131405532684431) (lf 8264979100320919928860) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 1044909887320743944) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072136) (lf 3416479) (lf 801722100888141844) (lf 82209907429036952849072136)) (node (lf 7852154901) (lf 9150269686876188377104) (lf 8560226109981379395658) (lf 7852154901)) (node (lf 14430134423) (lf 9298086847040151207976) (lf 14430134423) (lf 14430134423)) (node (lf 16577781975) (lf 122607492284452) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 107212584943640) (lf 9003001981259928535060) (lf 10268893333)) (node (lf 1116998273120665752) (lf 9150512881256066826256) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 138553297944732) (lf 9298086854736732602422) (lf 138553297944732) (lf 138553297944732)) (node (lf 974943) (lf 1044957721042681906) (lf 974943) (lf 974943))) (node (node (lf 1564815) (lf 819750800632234030) (lf 7674647266661679644710) (lf 1564815)) (node (lf 15503843527) (lf 7600896311467144855576) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 8265105228598277226574) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 1099000919389798492) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9731907717) (lf 3490133) (lf 936839987327189004) (lf 9731907717)) (node (lf 127555698237576) (lf 1117005970372755534) (lf 7674728341350577111096) (lf 127555698237576)) (node (lf 62128917192721) (lf 981870486714220572) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248952529) (lf 107758515421196) (lf 17248952529) (lf 17248952529))) (node (node (lf 14161191059) (lf 117660831105059) (lf 909808493555695636) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 6862945479326081286160) (lf 9003056058540317540434) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 9298239969427482083368) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130745) (lf 120959097602084) (lf 16712130745) (lf 16712130745))) (node (node (lf 85232590957988797898440714) (lf 783715955829489692) (lf 107756703318052) (lf 85232590957988797898440714)) (node (lf 2072763) (lf 8855446040869469945872) (lf 2072763) (lf 2072763)) (node (lf 12987084341976450596896) (lf 8043645209526441345082) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105473) (lf 891820484734795844) (lf 2105473) (lf 2105473))) (node (node (lf 12953329821) (lf 1080959579020197934) (lf 8560226090190170095654) (lf 12953329821)) (node (lf 14027366537) (lf 8265069170114444247064) (lf 14027366537) (lf 14027366537)) (node (lf 108807751488355205487820840) (lf 1080987063388209236) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309861) (lf 8117233999950018412552) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 828737101985251336) (lf 286725)) (node (lf 12953329809) (lf 1135014320159031342) (lf 936846584397053994) (lf 12953329809)) (node (lf 1712265) (lf 1008889885857841176) (lf 1712265) (lf 1712265)) (node (lf 136905372803303) (lf 8265123247394833252438) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10268844169) (lf 3539287) (lf 97859890708492) (lf 10268844169)) (node (lf 10994736881380117200906) (lf 119859854393428) (lf 8117459206319666413624) (lf 10994736881380117200906)) (node (lf 132506252353743) (lf 8265105201110486532124) (lf 132506252353743) (lf 132506252353743)) (node (lf 7718199347) (lf 122609103093772) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 878285499884830736) (lf 882786895388868628) (lf 14161436819)) (node (lf 101717107859607) (lf 8043537100045640073232) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 8264961095818015064110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018089) (lf 134148203995172) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550627475) (lf 878304192388087836) (lf 120952453464100) (lf 12550627475)) (node (lf 2072733) (lf 9298275985030361579536) (lf 2072733) (lf 2072733)) (node (lf 15101206689) (lf 9298086856935755857978) (lf 15101206689) (lf 15101206689)) (node (lf 8658034801) (lf 936856487451033668) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 7674647250169005228040) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 864793393975787578) (lf 936849882931986480) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 6420223628153316507676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056427) (lf 122606687084582) (lf 2056427) (lf 2056427))) (node (node (lf 3154255887) (lf 3195235) (lf 1098979471933243404) (lf 3154255887)) (node (lf 62125695688721) (lf 1080983768276009050) (lf 9002902928456405270596) (lf 62125695688721)) (node (lf 133605361377491) (lf 783718699776720936) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389599349) (lf 1004400583371014164) (lf 8389599349) (lf 8389599349))) (node (node (lf 83572884127876) (lf 107212048072720) (lf 7674674278363839266836) (lf 83572884127876)) (node (lf 31339772715033) (lf 7600878292670588829712) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555817045) (lf 8265069182209072152622) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 107758515421226) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832345243) (lf 1116982328255512604) (lf 945863679390810148) (lf 14832345243)) (node (lf 96718788228421268019740704) (lf 6862945483724127797272) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990887) (lf 9298086860234290741312) (lf 1990887) (lf 1990887)) (node (lf 9482761497348356702400) (lf 1004418178912763974) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1105927) (lf 3506497) (lf 8117513223126915891208) (lf 1105927)) (node (lf 31338833174565) (lf 927848738507571264) (lf 1044946171204288560) (lf 31338833174565)) (node (lf 43435743043599) (lf 8043564128240474112028) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 860285394489851912) (lf 7449927759) (lf 7449927759))) (node (node (lf 26939175854093) (lf 3252619) (lf 990906273405468684) (lf 26939175854093)) (node (lf 133603213598867) (lf 5756068777307456864272) (lf 7674755370644922777670) (lf 133603213598867)) (node (lf 51132995510293) (lf 9150422822457658785832) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147507) (lf 1044916484390510612) (lf 8121147507) (lf 8121147507))) (node (node (lf 7896026202252887867526) (lf 878294296514854936) (lf 7748542319452104507412) (lf 7896026202252887867526)) (node (lf 101717107875993) (lf 7896071233846752313360) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369941) (lf 9150666020136072118318) (lf 8389369941) (lf 8389369941)) (node (lf 16980549853) (lf 860288695843356722) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319067) (lf 963877533915988008) (lf 1098999263142838308) (lf 1319067)) (node (lf 11953940565910645915652) (lf 8855220865286147522584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 9150593972437638709312) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 1004423677142073424) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 97859890610188) (lf 13356032135)) (node (lf 57728186064937) (lf 1135014321366990912) (lf 9002902918560800620594) (lf 57728186064937)) (node (lf 8781650092016033906830) (lf 864776895999770652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 81370235961356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114359947894926) (lf 3359103) (lf 936830091722522644) (lf 114359947894926)) (node (lf 1387172460663029780) (lf 6862891436130552741904) (lf 8560280153176907939914) (lf 1387172460663029780)) (node (lf 15101255833) (lf 1116985074618368040) (lf 15101255833) (lf 15101255833)) (node (lf 66528440295481) (lf 122608700391460) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268876937) (lf 1008913529116033048) (lf 882796790993436708) (lf 10268876937)) (node (lf 11584834533905444192282) (lf 1080943082922999824) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 778327) (lf 8265105215404137693238) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1004410481391730744) (lf 2105567) (lf 2105567))) (node (node (lf 2214830097) (lf 878307492130979886) (lf 8560118003799113007142) (lf 2214830097)) (node (lf 14027382981) (lf 9150422813661565763608) (lf 14027382981) (lf 14027382981)) (node (lf 16040911015) (lf 9150593980134220103758) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 74769206706184) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1098953083654012936) (lf 1138821)) (node (lf 1335331) (lf 927841589735833654) (lf 1098979471933243434) (lf 1335331)) (node (lf 1663051) (lf 8043744270026546003992) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 9298167937122211463254) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885787659) (lf 3473755) (lf 114354578391052) (lf 2885787659)) (node (lf 91277957943850287122137102) (lf 131954482479188) (lf 7748569360841078079544) (lf 91277957943850287122137102)) (node (lf 15101206673) (lf 9150566931048665137180) (lf 15101206673) (lf 15101206673)) (node (lf 16443662515) (lf 120952655151116) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704425491) (lf 878294295977984016) (lf 990873288056373268) (lf 5704425491)) (node (lf 9076653869361651925158) (lf 9297915697060171284496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 7084387489496965791790) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360888) (lf 860288695038050342) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698373275) (lf 927848736091652124) (lf 882803388063301668) (lf 14698373275)) (node (lf 516155) (lf 6862891440528599253016) (lf 516155) (lf 516155)) (node (lf 876645) (lf 8855419042361449857082) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 990899676537126980) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 7674674271766769500168) (lf 2483101701)) (node (lf 100616656707719) (lf 107214866645050) (lf 891820483057057840) (lf 100616656707719)) (node (lf 6241738821) (lf 7600815248872875294748) (lf 6241738821) (lf 6241738821)) (node (lf 16980517099) (lf 122608834625599) (lf 16980517099) (lf 16980517099))) (node (node (lf 5301985295) (lf 3211625) (lf 990899676335603724) (lf 5301985295)) (node (lf 62126769446929) (lf 1080987066810892384) (lf 8560199085085080240196) (lf 62126769446929)) (node (lf 1089990970954113218) (lf 9297942731852075089960) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389566549) (lf 1004410478975811604) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910023) (lf 981891930814890000) (lf 9002839851673342902292) (lf 1677910023)) (node (lf 4362543129) (lf 8855256889685120040976) (lf 4362543129) (lf 4362543129)) (node (lf 6241869909) (lf 1008901980485746734) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227619420) (lf 105015708942384) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14832345237) (lf 783718705078321192) (lf 936857579513495588) (lf 14832345237)) (node (lf 1597507) (lf 8043537104443686584344) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1080969471202066496) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 1044957722384859206) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 81366276538380) (lf 4764803079)) (node (lf 26940786663433) (lf 963877535526600768) (lf 1098992666072973360) (lf 26940786663433)) (node (lf 114912858300615) (lf 9297942725255005323292) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 1004410478170505224) (lf 16175194319) (lf 16175194319))) (node (node (lf 26940249612301) (lf 3449251) (lf 1098993765584617484) (lf 26940249612301)) (node (lf 1089973376418857106) (lf 6862873421732043227152) (lf 9002947965552190685254) (lf 1089973376418857106)) (node (lf 12544308438262509879316) (lf 8855301938875533361192) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986667575) (lf 1099000914557960212) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759285257) (lf 878301993096364056) (lf 8117504222524730900500) (lf 31337759285257)) (node (lf 136902151184553) (lf 9150449830861283524624) (lf 136902151184553) (lf 136902151184553)) (node (lf 139103322218715) (lf 9150422830154240180278) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 891817741525762098) (lf 1056891) (lf 1056891))) (node (node (lf 1826977) (lf 1008913530189774888) (lf 828753594659766310) (lf 1826977)) (node (lf 47834057990151) (lf 7084369463003828371480) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876165) (lf 9298276011418640646208) (lf 1876165) (lf 1876165)) (node (lf 3522833) (lf 1004423677276291154) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9739988966106397196292) (lf 3490127) (lf 114354578292748) (lf 9739988966106397196292)) (node (lf 128105521160359) (lf 981897979403911246) (lf 8560226096787239862322) (lf 128105521160359)) (node (lf 5436465169) (lf 9298023790048298139676) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132323012656) (lf 14965571596) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1812111379) (lf 3473791) (lf 1098959680723779604) (lf 1812111379)) (node (lf 30239992635415) (lf 8043483056850111528976) (lf 8560235120479169036368) (lf 30239992635415)) (node (lf 2040033) (lf 9298122875837170237480) (lf 2040033) (lf 2040033)) (node (lf 13872496543863466164280) (lf 111063492804644) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393353) (lf 1116999920173121560) (lf 1098969576328445988) (lf 12416393353)) (node (lf 12550824091) (lf 8855401004873196158992) (lf 12550824091) (lf 12550824091)) (node (lf 1827031) (lf 9150593966940080570422) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 1004417078461595704) (lf 2056383) (lf 2056383))) (node (node (lf 4362346521) (lf 107214061338670) (lf 7748515307749944885286) (lf 4362346521)) (node (lf 1712327) (lf 8043645190834743672856) (lf 1712327) (lf 1712327)) (node (lf 9076870068535266164902) (lf 981902372551442516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 990866690986311688) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 8560036922513145774088) (lf 1138823)) (node (lf 417827) (lf 981891933365026870) (lf 1044949469739221034) (lf 417827)) (node (lf 7181393995) (lf 8265123213309972791320) (lf 7181393995) (lf 7181393995)) (node (lf 16175145129) (lf 9298167939321234718810) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624270987) (lf 3375457) (lf 134148203610124) (lf 13624270987)) (node (lf 130854635823246) (lf 1008923975214694486) (lf 8117513249515194957880) (lf 130854635823246)) (node (lf 1728595) (lf 9298167905236374257692) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 134148203995148) (lf 16846315699) (lf 16846315699))) (node (node (lf 5704458261) (lf 878301992559493136) (lf 7305712375291212873748) (lf 5704458261)) (node (lf 1515577) (lf 783705505637187600) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 9297996778346138517550) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255266907) (lf 1004411579695415334) (lf 8255266907) (lf 8255266907))) (node (node (lf 10477894764999764770828) (lf 981874339434151964) (lf 1098976173398310948) (lf 10477894764999764770828)) (node (lf 1564859) (lf 7895909108658213191704) (lf 1564859) (lf 1564859)) (node (lf 843811) (lf 9150666026733141884986) (lf 843811) (lf 843811)) (node (lf 17249050849) (lf 1044957722250641476) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 9002839845076273135624) (lf 4630618117)) (node (lf 127005875298439) (lf 1008913531397734458) (lf 990899676335603760) (lf 127005875298439)) (node (lf 5436383245) (lf 8264898035527627112476) (lf 5436383245) (lf 5436383245)) (node (lf 1974501) (lf 860268901815189512) (lf 1974501) (lf 1974501))) (node (node (lf 13892722831) (lf 3375473) (lf 990900775847247884) (lf 13892722831)) (node (lf 11216124835161333628944) (lf 1135030262339436640) (lf 8560226106682844512324) (lf 11216124835161333628944)) (node (lf 8929206034056095482002) (lf 8264961092519480180776) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 909808494965243924) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268893319) (lf 1080971122617221136) (lf 7748515297854340235284) (lf 10268893319)) (node (lf 8120639513) (lf 7600896307069098344464) (lf 8120639513) (lf 8120639513)) (node (lf 6241869853) (lf 8855401021365870575662) (lf 6241869853) (lf 6241869853)) (node (lf 1711438235534524508) (lf 122608700391472) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 270351) (lf 837761900606865448) (lf 1044946171204288548) (lf 270351)) (node (lf 680003) (lf 9297915701458217795608) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 8265105220901695832128) (lf 1597603) (lf 1597603)) (node (lf 3482023) (lf 1004417079669555274) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 909808493555515404) (lf 9597689991)) (node (lf 57727112241161) (lf 1008911880586788928) (lf 1098999263142838320) (lf 57727112241161)) (node (lf 131405532717255) (lf 8855256896282189807644) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 936853734980976648) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509529617) (lf 3219847) (lf 747678904554389524) (lf 44533509529617)) (node (lf 7852204083) (lf 8043465042451602014224) (lf 9003002008747719229510) (lf 7852204083)) (node (lf 12618104422856248573974) (lf 8265069178910537269288) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 12818186276) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428896601853558792) (lf 878307490654584856) (lf 8560235087493820203028) (lf 10330428896601853558792)) (node (lf 1116998273120780456) (lf 8043708236831480463376) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138553499295962) (lf 9150449851752004452406) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007735) (lf 990896933328093234) (lf 1007735) (lf 1007735))) (node (node (lf 1826971) (lf 1116999921246863400) (lf 1044926379994775590) (lf 1826971)) (node (lf 12027736550504384708614) (lf 9150404799263056248856) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 1080977167783460942) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 1044956066809110620) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9731907719) (lf 3195219) (lf 91262686642188) (lf 9731907719)) (node (lf 127555698237606) (lf 1080977171206242382) (lf 9003056040948131495986) (lf 127555698237606)) (node (lf 7584096337) (lf 9150512887853136592924) (lf 7584096337) (lf 7584096337)) (node (lf 16175194321) (lf 105015708942348) (lf 16175194321) (lf 16175194321))) (node (node (lf 10134659219) (lf 89620667195420) (lf 9002758786880050085908) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 9297861653864642740240) (lf 9003056057440805912656) (lf 93694038668630720082395158)) (node (lf 136354475983000) (lf 9150593959243499175976) (lf 136354475983000) (lf 136354475983000)) (node (lf 136905775554745) (lf 122609505796132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959660571) (lf 1135014318682636312) (lf 134148203560996) (lf 3959660571)) (node (lf 12953542813) (lf 8855419019271705673744) (lf 12953542813) (lf 12953542813)) (node (lf 12986944728738600452128) (lf 9298276005921082507318) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1958079) (lf 1044940129259290680) (lf 1958079) (lf 1958079))) (node (node (lf 6510092321) (lf 981891932828155950) (lf 7674755353052736733222) (lf 6510092321)) (node (lf 15637995657) (lf 9298023787849274884120) (lf 15637995657) (lf 15637995657)) (node (lf 66527500754985) (lf 1135024762163740756) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178789) (lf 6789068426640514777096) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3375413) (lf 936823494652854280) (lf 1204363)) (node (lf 1368103) (lf 1080971125167358006) (lf 936846584397054000) (lf 1368103)) (node (lf 1053962173398212802) (lf 9298167903037351002136) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960491) (lf 9298276037806919712880) (lf 7449960491) (lf 7449960491))) (node (node (lf 15944059559941) (lf 3490145) (lf 909828284765110284) (lf 15944059559941)) (node (lf 26941189333009) (lf 1117010368419266646) (lf 9003056044246666379320) (lf 26941189333009)) (node (lf 102158438020456222141603906) (lf 6715398561528040243240) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306159701) (lf 1004393986301149204) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86321931657349) (lf 878307490117713936) (lf 9002812830075578630164) (lf 86321931657349)) (node (lf 8120639543) (lf 9150368766067990708240) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675162) (lf 8265006131814288850990) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 1004423674323501094) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164980977407000588) (lf 1008892084880957468) (lf 1044936275599491108) (lf 10478164980977407000588)) (node (lf 11806208975238511067168) (lf 9150287705672744402968) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1990885) (lf 7896134310629814681664) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 909835982755938374) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 7748569334452799012872) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 1116999922454822970) (lf 990900775847247920) (lf 8486322021408760414342)) (node (lf 1495245659191197708) (lf 6715398554930970476572) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 1957999) (lf 122604673597448) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3506545) (lf 990902974870536204) (lf 13892706439)) (node (lf 7718002739) (lf 1135039058432458864) (lf 9002956971651933814852) (lf 7718002739)) (node (lf 64327135158341) (lf 7600896320263237877800) (lf 64327135158341) (lf 64327135158341)) (node (lf 136355885498596) (lf 945837291984273428) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14429642899) (lf 1135014318145765392) (lf 7674737328758622568468) (lf 14429642899)) (node (lf 66524279021593) (lf 9150422809263519252496) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555767837) (lf 9298140893534214635566) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050869) (lf 120952655151152) (lf 17249050869) (lf 17249050869))) (node (node (lf 778267) (lf 927848736896958504) (lf 1044949469739221028) (lf 778267)) (node (lf 1728707) (lf 7600842268271616311320) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 8855419045659984740416) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 1044946171204460618) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 1044916484389896204) (lf 11208351879)) (node (lf 31338833158153) (lf 1080971125838446656) (lf 7305793456577180106802) (lf 31338833158153)) (node (lf 8781650092566125297862) (lf 8855274910680699322396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 1098983321566609416) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849055752) (lf 3441021) (lf 828743699055018004) (lf 82209907429036952849055752)) (node (lf 3825508373) (lf 9297843639466133225488) (lf 9002947967751213940810) (lf 3825508373)) (node (lf 16577650887) (lf 963862685006069800) (lf 16577650887) (lf 16577650887)) (node (lf 16577781943) (lf 105015708942372) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893321) (lf 963859940656201752) (lf 9003056024455457079316) (lf 10268893321)) (node (lf 1531963) (lf 9298086833846011674640) (lf 1531963) (lf 1531963)) (node (lf 138553499295900) (lf 1008906378532257846) (lf 138553499295900) (lf 138553499295900)) (node (lf 115457138689183988937637950) (lf 1098983324385181746) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826959) (lf 878301994572759086) (lf 9002812839971183280166) (lf 1826959)) (node (lf 13893165191) (lf 837753099212242968) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 9150548944137946316878) (lf 16040927463) (lf 16040927463)) (node (lf 3244315) (lf 1099005865245966440) (lf 3244315) (lf 3244315)))) (node (node (node (lf 92919001325701) (lf 3359063) (lf 990883183660941324) (lf 92919001325701)) (node (lf 58827831894059) (lf 1135020366734786638) (lf 7748515317645549535288) (lf 58827831894059)) (node (lf 12396716473473078771728) (lf 1008892084881096732) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153054011731804368) (lf 122608700391436) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013723795) (lf 123158389325859) (lf 990873288056324116) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 7084306408210998558736) (lf 9003056064037875679324) (lf 93696104730988573316399126)) (node (lf 50033349713947) (lf 9298275998224501112872) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018101) (lf 120952655151140) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361555) (lf 878297595318222876) (lf 108856349163556) (lf 10537361555)) (node (lf 16980074653) (lf 9150593946049359642640) (lf 16980074653) (lf 16980074653)) (node (lf 15101305041) (lf 8265006138411358617658) (lf 15101305041) (lf 15101305041)) (node (lf 8658067577) (lf 1004411581708681284) (lf 8658067577) (lf 8658067577))) (node (node (lf 15100813469) (lf 1080971124630487086) (lf 9002956955159259398182) (lf 15100813469)) (node (lf 1908933) (lf 8855364980474223640600) (lf 1908933) (lf 1908933)) (node (lf 13282160193960349040680) (lf 1117015860944044116) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326245) (lf 9002677715489687502856) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 936823494652755976) (lf 155655)) (node (lf 15100813457) (lf 878304194132918326) (lf 1098976173398310954) (lf 15100813457)) (node (lf 15638077577) (lf 1080947480969510936) (lf 15638077577) (lf 15638077577)) (node (lf 16175145191) (lf 9150566962934502342742) (lf 16175145191) (lf 16175145191))) (node (node (lf 11342585993) (lf 3359067) (lf 101158828245004) (lf 11342585993)) (node (lf 1433647) (lf 123156241842260) (lf 8560181064089500958776) (lf 1433647)) (node (lf 123709085573265) (lf 9150548916650155622428) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 122609505796108) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 734172510832263184) (lf 909808493555744788) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 8264898028930557345808) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 8855256906177794457646) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 134155384815652) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698111123) (lf 864780749122306076) (lf 127550328537124) (lf 14698111123)) (node (lf 138551351525532) (lf 6198808653873847435288) (lf 138551351525532) (lf 138551351525532)) (node (lf 17248821409) (lf 1008908577555513402) (lf 17248821409) (lf 17248821409)) (node (lf 8658034785) (lf 1004417079266902084) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3408183) (lf 9002812823478508863496) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 878307492936286266) (lf 990893079265738800) (lf 88859811120682653817520134)) (node (lf 5436432453) (lf 6715371533333206204444) (lf 5436432453) (lf 5436432453)) (node (lf 1925323) (lf 105015306608690) (lf 1925323) (lf 1925323))) (node (node (lf 5301739535) (lf 3309923) (lf 909834881834975244) (lf 5301739535)) (node (lf 35737416572945) (lf 1080983770423492698) (lf 7674755369545411149892) (lf 35737416572945)) (node (lf 120410953375891) (lf 8264925063722461151272) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306045013) (lf 828743701672427540) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 85771907383428) (lf 963859940119330832) (lf 7748461254658811691028) (lf 85771907383428)) (node (lf 66524279136297) (lf 819734302656217104) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321755) (lf 8855364992568851546158) (lf 6510321755) (lf 6510321755)) (node (lf 16846119099) (lf 122610311200810) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805813397) (lf 1116999920441557020) (lf 990899676335603748) (lf 10805813397)) (node (lf 12953526433) (lf 7084306412609045069848) (lf 12953526433) (lf 12953526433)) (node (lf 1892547) (lf 963875879145603136) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 990900776048754758) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 9002956938666584981512) (lf 1006706695)) (node (lf 22542605918217) (lf 105564055699520) (lf 1098989367538040880) (lf 22542605918217)) (node (lf 100948774286038799349235726) (lf 8264925057125391384604) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 860288693024784392) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175854089) (lf 3375481) (lf 1044949469739221004) (lf 26939175854089)) (node (lf 837769598262853778) (lf 6198790635077291409424) (lf 8117477228414757322822) (lf 837769598262853778)) (node (lf 64327672045589) (lf 7600923341861002149928) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147495) (lf 1044957719029415956) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 783715955561054232) (lf 8117477200926966628372) (lf 1253401)) (node (lf 136901614297257) (lf 8043645186436697161744) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241820701) (lf 9298239972726016966702) (lf 6241820701) (lf 6241820701)) (node (lf 2072821) (lf 882810542271004722) (lf 2072821) (lf 2072821))) (node (node (lf 1319063) (lf 981877088682983464) (lf 1099005860212703268) (lf 1319063)) (node (lf 125357547602052) (lf 9150368770466037219352) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908965) (lf 9298167925027583557696) (lf 1908965) (lf 1908965)) (node (lf 3440913) (lf 1044957723055947856) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3408207) (lf 101158828146700) (lf 1122313)) (node (lf 57727649128457) (lf 113260637093966) (lf 8117477217419641045042) (lf 57727649128457)) (node (lf 1712209) (lf 8265006121918684200988) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323209296) (lf 122605478772748) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 936836693155233928) (lf 3383707) (lf 945837291111481364) (lf 936836693155233928)) (node (lf 1387172460662915092) (lf 7084252365015470014480) (lf 9003002010946742485066) (lf 1387172460662915092)) (node (lf 2040023) (lf 1134999473396285480) (lf 2040023) (lf 2040023)) (node (lf 66528306077753) (lf 108864469516324) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416393365) (lf 1080953530968047640) (lf 909818389160312868) (lf 12416393365)) (node (lf 11585104751532957909034) (lf 1116971880478834704) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 778319) (lf 8855401025763917086774) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 891817741928415288) (lf 2105535) (lf 2105535))) (node (node (lf 4362346525) (lf 927837191689322542) (lf 9002839861568947552294) (lf 4362346525)) (node (lf 1630405) (lf 9297996766251510611992) (lf 1630405) (lf 1630405)) (node (lf 16577781959) (lf 9298167932724164952142) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 801715503818178568) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 747672308155727880) (lf 1204357)) (node (lf 303139) (lf 927848737836482614) (lf 990899676335603754) (lf 303139)) (node (lf 6107553867) (lf 8265105198911463276568) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803301) (lf 9298276023513268551766) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033271307) (lf 3490139) (lf 115454224236556) (lf 5033271307)) (node (lf 131403384938639) (lf 136352529055828) (lf 8117504242315940200504) (lf 131403384938639)) (node (lf 16174948497) (lf 9298140883638609985564) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 122610311200780) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946361877) (lf 783715955024183312) (lf 1098959680723877908) (lf 1946361877)) (node (lf 9076653869361651925142) (lf 6715398548333900709904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 837765193840148526) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 1004403883113906214) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 107212853379100) (lf 891810587452260388) (lf 8043618171440365453450)) (node (lf 516151) (lf 7084252369413516525592) (lf 516151) (lf 516151)) (node (lf 876647) (lf 8855446063959214129210) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 1004423676336767044) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 7748461248061741924360) (lf 4630585349)) (node (lf 127005875314855) (lf 963877535123947578) (lf 909834881834975280) (lf 127005875314855)) (node (lf 5033730061) (lf 756690504942682140) (lf 5033730061) (lf 5033730061)) (node (lf 1974507) (lf 105012487356424) (lf 1974507) (lf 1974507))) (node (node (lf 9731956875) (lf 3309929) (lf 1044942872669356044) (lf 9731956875)) (node (lf 11215908654132681310224) (lf 1080987068958376032) (lf 9002920942854914785348) (lf 11215908654132681310224)) (node (lf 981902380672499858) (lf 6863008542915004121128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852564565) (lf 891794096455729172) (lf 7852564565) (lf 7852564565))) (node (node (lf 3691192343) (lf 1008895936393117712) (lf 7305793440084505690132) (lf 3691192343)) (node (lf 8120705081) (lf 9150404794865009737744) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605909) (lf 1080959575597416494) (lf 68725718605909) (lf 68725718605909)) (node (lf 1711438235534573684) (lf 122607894986800) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 990879889489084564) (lf 878297596123529256) (lf 1098987168514752548) (lf 990879889489084564)) (node (lf 565315) (lf 8264898033328603856920) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1116998268757901376) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 1098987173548294214) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 81367081844748) (lf 2617368583)) (node (lf 57727649128487) (lf 981890282822516800) (lf 990907372917112880) (lf 57727649128487)) (node (lf 131405666967755) (lf 7084369465202851627036) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194287) (lf 891787499385962504) (lf 16175194287) (lf 16175194287))) (node (node (lf 44533509398541) (lf 3506553) (lf 1044956066809085964) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 7084234350616960499728) (lf 8117513257211776352326) (lf 8929061901273685835922)) (node (lf 1761367) (lf 9150449844055423057960) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 105014500835364) (lf 16712130803) (lf 16712130803))) (node (node (lf 84626873552489231146975240) (lf 837759151089598488) (lf 8560226080294565445652) (lf 84626873552489231146975240)) (node (lf 136902151184537) (lf 9298023783451228373008) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709890977949) (lf 864791189650931766) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056887) (lf 1004411580500721714) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 1080956280485314600) (lf 882796790993518630) (lf 1269911)) (node (lf 12027736550504854511682) (lf 819738700702728216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547845) (lf 963883575726997582) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 1044950569250971730) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061023700435124228) (lf 3539279) (lf 120952453365772) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 981897981551394894) (lf 9002947954557074407474) (lf 128104447402121)) (node (lf 62128917192783) (lf 7896134290838605381660) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991730552880) (lf 122606686879756) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3422724115) (lf 3506559) (lf 6567788569145960087572) (lf 3422724115)) (node (lf 65424633258023) (lf 8264843985735028801552) (lf 9002956978249003581520) (lf 65424633258023)) (node (lf 1843353) (lf 8265123222106065813544) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259417144) (lf 111057050353700) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6789122479188201341064) (lf 1134990677302861848) (lf 3221569572) (lf 6789122479188201341064)) (node (lf 16845856947) (lf 9150548910053085855760) (lf 16845856947) (lf 16845856947)) (node (lf 1827023) (lf 9298167919530025418806) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 1004418177973239864) (lf 2023663) (lf 2023663))) (node (node (lf 6509830169) (lf 963865988708352046) (lf 8560172046994641551398) (lf 6509830169)) (node (lf 14027382921) (lf 8265006119719660945432) (lf 14027382921) (lf 14027382921)) (node (lf 1908841) (lf 1008923970718318676) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 1098953083653816328) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 828737101985300488) (lf 1204359)) (node (lf 1368227) (lf 1008906383028650038) (lf 1098999263142838314) (lf 1368227)) (node (lf 58829174300683) (lf 9298140881439586730008) (lf 58829174300683) (lf 58829174300683)) (node (lf 16712016041) (lf 9150666047623862812768) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624369291) (lf 3408225) (lf 990889780730806284) (lf 13624369291)) (node (lf 1071961176664227982) (lf 1008923977362178134) (lf 9002956965054864048184) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 9150666010240467468316) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 105013292859412) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704491029) (lf 837759150552727568) (lf 7674647256766074994708) (lf 5704491029)) (node (lf 4362543159) (lf 7895990169053459496976) (lf 4362543159) (lf 4362543159)) (node (lf 138003407855771) (lf 7600923345159537033262) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 1004413778718703654) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127537679366701088780) (lf 981891931620196380) (lf 882806686598234148) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 8043483061248158040088) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 9298239979323086733370) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 1098986074036666436) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 7748515291257270468616) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 1080966176089964602) (lf 1044942872669356080) (lf 6715398561535624495238)) (node (lf 6241787917) (lf 8855193845887406506012) (lf 6241787917) (lf 6241787917)) (node (lf 2072817) (lf 666607518017028104) (lf 2072817) (lf 2072817))) (node (node (lf 11745222795) (lf 3441009) (lf 1098987168514752524) (lf 11745222795)) (node (lf 1466419) (lf 1135030264486920288) (lf 9002947964452679057476) (lf 1466419)) (node (lf 51132995625029) (lf 9150404808059149271080) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 1004413777510744084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282175639) (lf 1116982327450206224) (lf 8117450179329202356244) (lf 12282175639)) (node (lf 35737953443865) (lf 837748701165731856) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605853) (lf 9150548926545760272430) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599029) (lf 122609103093808) (lf 16980599029) (lf 16980599029))) (node (node (lf 778273) (lf 878304193193394216) (lf 1098989367538040868) (lf 778273)) (node (lf 1614019) (lf 6715398552731947221016) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 8855401031261475225664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 1004418179181199434) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 936830091722391564) (lf 10134560903)) (node (lf 31339370061861) (lf 1008911876090257472) (lf 1099005860212703280) (lf 31339370061861)) (node (lf 113813078204559) (lf 9150404801462079504412) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 1004418174752014344) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907356971112272592904) (lf 3375485) (lf 81366679322644) (lf 82209907356971112272592904)) (node (lf 3422855189) (lf 8264825971336519286800) (lf 7748569370736682729546) (lf 3422855189)) (node (lf 14430134471) (lf 8855364989270316662824) (lf 14430134471) (lf 14430134471)) (node (lf 16577880279) (lf 14965669924) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428900450345598984) (lf 927831143637172248) (lf 9002956945263654748180) (lf 10330428900450345598984)) (node (lf 1116998273120780440) (lf 8265069165716397735952) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123160135155868) (lf 9298023804341949300790) (lf 123160135155868) (lf 123160135155868)) (node (lf 1007727) (lf 1004423675128807474) (lf 1007727) (lf 1007727))) (node (node (lf 1237135) (lf 1134999476013858856) (lf 1098969576328527910) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 9297978751853001097240) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 1135020364117213262) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 1044957723861254236) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10268778631) (lf 3277139) (lf 828753594659684364) (lf 10268778631)) (node (lf 127554691580040) (lf 1080977173353726030) (lf 7305793459875714990136) (lf 127554691580040)) (node (lf 6510223377) (lf 9298086840443081441308) (lf 6510223377) (lf 6510223377)) (node (lf 17248952553) (lf 122607894986764) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403094675) (lf 102265520676922) (lf 801722100888190996) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 6420223621556246741008) (lf 8560280157574954451026) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 9298167911833444024360) (lf 1794139) (lf 1794139)) (node (lf 16712130793) (lf 115455096930340) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107144219) (lf 756694358065217564) (lf 97859890708516) (lf 6107144219)) (node (lf 16980123835) (lf 9150566924451595370512) (lf 16980123835) (lf 16980123835)) (node (lf 12987084341976450695200) (lf 7600923351756606799930) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1827007) (lf 1098983324787834936) (lf 1827007) (lf 1827007))) (node (node (lf 10805813401) (lf 1008901984982138926) (lf 8560199068592405823526) (lf 10805813401)) (node (lf 1712325) (lf 927825091759816728) (lf 1712325) (lf 1712325)) (node (lf 66528037642281) (lf 1008926169741606996) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 7231790284410349322248) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3391797) (lf 990866690986606600) (lf 1335435)) (node (lf 30239724216359) (lf 1116992774085738550) (lf 1044932977064558640) (lf 30239724216359)) (node (lf 981897982089117834) (lf 9150666008041444212760) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255266891) (lf 12818571276) (lf 8255266891) (lf 8255266891))) (node (node (lf 1946296333) (lf 3514795) (lf 936849882931986444) (lf 1946296333)) (node (lf 62125695688745) (lf 1135024766928781398) (lf 7674737355146901635140) (lf 62125695688745)) (node (lf 102158438002440724053245970) (lf 6862972514117985091624) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131123) (lf 105013292908564) (lf 8121131123) (lf 8121131123))) (node (node (lf 702645114753925252) (lf 927831143100301328) (lf 7231952420594004721684) (lf 702645114753925252)) (node (lf 35737953558569) (lf 9297942718657935556624) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029609626) (lf 8855301942174068244526) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 1098983323579875366) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478164982626875768844) (lf 1008913529384468508) (lf 1098979471933243428) (lf 10478164982626875768844)) (node (lf 11806492703664705568816) (lf 9297861658262689251352) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876163) (lf 8265069192104676802624) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 1004413780866187334) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 8117504215927661133832) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1135009371618508858) (lf 936859778536783920) (lf 8486322024707295297670)) (node (lf 1695823) (lf 7084333436405832597532) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1004393985495842824) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3539313) (lf 1044946171204288524) (lf 13892968591)) (node (lf 102816619585683) (lf 1135039060579942512) (lf 8560280149878373056580) (lf 102816619585683)) (node (lf 46734814781461) (lf 837761895305265192) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908754148) (lf 1004418175557320724) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12282159239) (lf 734172511369134104) (lf 7748524305053594992660) (lf 12282159239)) (node (lf 106115288719529) (lf 9297996761853464100880) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389402717) (lf 8855446057362144362542) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719069) (lf 122610311200816) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 188431) (lf 92369916166184) (lf 1098992666072973348) (lf 188431)) (node (lf 1613893) (lf 783709903683698712) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 9150566950839874437184) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 1044957722653294666) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3375437) (lf 1098959680723648524) (lf 13355835527)) (node (lf 57728185999397) (lf 1116998271643877440) (lf 8117450195821876772914) (lf 57728185999397)) (node (lf 8191291231262545068174) (lf 9150422815860589019164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913457) (lf 1098953083654496264) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87970662170760) (lf 3473789) (lf 882786895388770324) (lf 87970662170760)) (node (lf 7852204069) (lf 6198808649475800924176) (lf 8117513259410799607882) (lf 7852204069)) (node (lf 9076798001593970114710) (lf 981877083783987240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 122607894986788) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393367) (lf 963877532842246168) (lf 91262686642212) (lf 12416393367)) (node (lf 32439015923739) (lf 963849490866536464) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1080963973643927606) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 1099000916571226162) (lf 2105595) (lf 2105595))) (node (node (lf 8191210140627507527822) (lf 837765199141748782) (lf 7231952430489609371686) (lf 8191210140627507527822)) (node (lf 14430036103) (lf 8043618169236979400728) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 9298122896727891165262) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 1099005860212703327) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10268778629) (lf 3408215) (lf 1044926379994693644) (lf 10268778629)) (node (lf 10994520702000933650442) (lf 1135020368882270286) (lf 8117450199120411656248) (lf 10994520702000933650442)) (node (lf 15101206735) (lf 1080949679992766492) (lf 15101206735) (lf 15101206735)) (node (lf 7852679251) (lf 108858027065356) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 123156241842243) (lf 1098959680723828756) (lf 14161207443)) (node (lf 101717107957927) (lf 7600815242275805528080) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694811) (lf 6863008546213539004462) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712114409) (lf 122610311200804) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361547) (lf 819744752848519196) (lf 111055640854564) (lf 10537361547)) (node (lf 1581213) (lf 9298167898639304491024) (lf 1581213) (lf 1581213)) (node (lf 17248821469) (lf 8855301948771138011194) (lf 17248821469) (lf 17248821469)) (node (lf 8658067569) (lf 909834889686761540) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805780625) (lf 1116988376039227438) (lf 9003001991155533185062) (lf 10805780625)) (node (lf 1613961) (lf 9298086838244058185752) (lf 1613961) (lf 1613961)) (node (lf 13282196222757368004648) (lf 1135030259721961556) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162407) (lf 747672307484622856) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p36981 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee41f1442187761082211c3bb084512ce1de84b28a4315ac290451d8ad6147228dc56b0a35147e2b5851e8b1315a42c454058772502a9efc34928094f261de93c88b6b16d49ef535f84324d7a9a3c397268d21de0208876a847172435c542187ee038aa0fc64f0cf95076073805d0475506e0a9941991321f5646687d4852b08dc11e85e50529505e14880bb0166022a3f6c7ed038550562e486190b4a1ae2441c89f110520a64668828a82701740ef51f183fe039a878d0f123e150462f485e10e19503e2e683c6a81b062c094540b80ca17ac1f15409817602dc01243c5875e0f12a03c5a7003608eaa02c3970daa04dc18751ed8ac21e3c2bb50f38f1e14f408893eb270e4ffa258c3bd096143c687890f3099247b2878c4c1097a43c2a01c53d27c150061cc80b3266d4ffe0f3817503314ff626092b8a577132426092baa7f7062c05781de90ff1e1c2b293f5092e221c44488e711b6225443f85770366134a9fcc7870a7a4fac9fbc1e9114206643f4c8490fd14f860fa93e0a7eb05e438b84970a054fce04281ff02dd4efe9df91a521be12ec8d3457b8ac215ea9f8c64b0c9216da9f7c397026e0c2a374c1e90a7a15843c385770dd24fb644c88cb919a232a9f5c56103d214f42bb4327864e4fac5d3832317454fae19d832919610c9e19e832706722f329f4cdad1b6e125c6de53d98bc218629ead15b258212fc97c44b18d2e12c28fed3d927a947c687a91fd097e47c2766cecd1fa612fc7cd5251a472443c25f92508963041425853e799ca30240358b66a7cb27544b6806b12714f8e04f8adaa7c315843c7857726da0e8a9efc5a7003608f29eec1c5039e05ba9edc4e90959203641d880ca7b34f6419b8321196d4f6666783251aa94f5e0e681d902dd4f565ea8bb3063e2fca9e9c0fb09654f46009801b01154f3e00b808aa79b15b42b484f4a797016411e53c98ad615b425653c78bd217943bc53c583ee05ba9e1c2a51a414f061de80fb09614efe9df90e7096e43a29dfc4c5097e47029dec3bd09614eee2ea804d0bfe01c4457c8af0f77224c3dd50b7a16e430422090c8a7734a949578441256d4ede10b85e104714ed6052828ca7671df43528730a76307e4072429787320a5a9d7c5bd0bfd09fe109808d04fd4eb614993ab8cae194c2db43ab8f460eaa9d4c437086a10ac95553a7a74e406c0659086a74f033c0698fe8a74b0e54344868d06e10a161098093050921464498850a747172c3a386b8a7431d2435d47cf90761f3a822d045209212f481c539f8b461694394531d8bd64c723b6c11703310a663b6876b0ed208cc18981d705314e7605980e4a7371e0c1d053998ac21e2c23d8578a72f1c643c88778a70b0ee42b7856d07c51c1e10393848df31be4383877881d3024c14140e381d207240715395853e0aa458953938b6e1acc31d44b5820a12d217cc38f05f11ee63dc884ca6d30e2c9b453918772017c05f83e2a71f0bfc98e538d804a04ec161830ea71720f4407c8e7101d4e262b08579032e4e1e44b885591b61f8238dc85510c91c6638d87190b6d4e1605980e6a03b46048e98247203908ee10b823aa63b085c98e538387261e741a183aaa70318ac210841d003e1c7c2db537f87260eaa9bec5c90e0218629bdc1bb01b14de610280e8a6ef05dc28253758c820a7c33753738c82087c14644618ade02fc23053718166038a9b7c56103ea4da42bc936d908a227644f889ca6d70e3c18f936983ea0e929b3c71702f20da29b2c3950e4a19243bc53638ad60e543938778a6c308241d5535f8d2e0414165535d81664d6e10280dea6b3176c02983d4a6af091c9aac21b26a701bc9a8c7f70f7323543dc534f90fa239c3e8534d84c201ba9a5c26104354d2612d821aa68f1b7c0a1830ea68b19dc3398778a6871a5439382cca68307a40e185770fd6239c44a533f82621b2499ec1570dde4cee3ec889f119d4ce60e481c7052e1dbc18853378c9e0a5a99ac38f025e1b2c17d86ef104a239c46341298e3a1472091c129001e048a999c0f701ea077a456c5d7000a17fc3ffc8ad0ffd118632c8460a6630e6414a532f8ade1964232530f84324c3a996c56f08c122d6402885b9126216a42ac8e711691ea63d48854800b001400085d7044922b646988aa90c722ec4314877876e4cb2403c8d3100d1ec63d888768f5b1eb445648578f5a215a400c8d510014cb62e783c685230e64148532b90022354404532991a61ffa993c5d70bfd4c9644d87c991761f220a0c13d0282009209dc13f02760092991c71d03061472990c0a50542036a98fc5c70cf94c76032823ca63720bc47388d687470e2c1d153198c8211d43c5856303e615e498bc89b0f6b1ed445c866c8d831d9c3b182948d771b042ce86baa62b4c541978317065632da98ad3151aaa0c646675315863a0ccc6585313a6264c5419a831d17994c569898d5506362fca989c32f062e0cb45ea5311a1420324818530f81f21a34165528ba61e49fc217928aa61f10c421c9278a61b130c25b9296a6170bfc1ab421b841e086a984c2170b4a0b0411f5307a60a297448e82a513c94c1698289fd054224d2588c2a3055a2c42982c2a3055a2442981c05d00c2077a980c2a3055a2c727f1d3011fc600a4016904c9fc74c047f880331fc54c060158031006e3f9297fc1f50741) (ReplayFast.packedGroup 6 0x10e4218922ea9d348d42179242a9cf0294320939aa9cb1e0c1d154e38f92226c2ba54e1814a0a8406c54df8a861e042bc5375913622e43e48895101e0aac052864126ea236412a80da86d705d4389836aa9bb1e7c2c454d98f065362a6dc7a10cf953661d194d78e665356461883ea9a7047408d8024a9a31e8ca5b54cf81464cc2a66c57b2832055aa1bc78b286e4e623e3c7d50f8d06ee0dd94a6a99705d4a64c19b10aa225c2ba54c78ffa214aa62c1d702dd530e38b840f0a0953061d0945102ad52fe09d8310a97b02b422554bb8e4e1482a5cc6150cf952de100834b26fd05ce0b98198a96b18d42db54b38aba147aa58c13309a9020e04194af83fe037aa56c47b055a5192a55c137061d52a615080a5294f0e8ca3680d8858b1c8416254a58162039a162c185058a0dc2a39c641054651caa51c0870e0d51cea3994a1a8ae19b2a4fc77f0a9605dc388840f0e6651e4282549d8fc61f540a9549b831a147a3f6c8550fd9526639987e98fd2238aa4bc08701c552560cd944101b1524e05993b0a92304dc188548f810a47c2a46c3db0b6d522e02c823aa91350dc2bc537ba6f6066aa43c855033d52160988156a90707f42a98588a8ab51540a854818306147aa3fc4c1256151f63888504a8f70fcc073547990762382a29d4530cd951de0c687270a3d51d61ec845e8ce304440cc466b8ce21d44335547383ce51baa34d46928e3211444e857aa8df1e341d1546d8f962112a35c0b3266151a63c783a2a8cf227440a54658f1e0e8ca31d36d0af1518645c866ea8bf05d40cd544f8f1e513aa2ed235086a4242a2dc19b270e15e2a2cc71d0a3d515e42388bea8ab21543e95453a89615eaa28c7d91089513e19b849ea89b05dc38884970a05512e44e88bca89302cca23c64f2661511632c9330a887191c14647cd81b61f3433754418f921f92a1fc7b1109d50f63888502a87710bc8d15439a84e50de39994359186225aa19d32501b550c612a9186a85f0e4c1d5542d908a22748f6542b901a1fc29fdc8a31129015e3d9889480ab015402b81dea7eb00243f753db8b8e18629dac20126fd4eb60e188a6a737036433687cd8f9a22fa9cac64d08c54e4e00a808aa71b1c444665389814e036a9c0c64d0cf94dde8bd85c123114dce2a19426a6df12f4882536b816e0a429b0c64f05254d5e4178368a693041434b82cca683002c00b8126a673230c39a5335877a4f6a990c39727194c662e59392a5ff15849a051fd8a4e4c6214ac217052921fe364887e91e30e649d648ef83d24e22476c02d26ad15de3c3857691d70a7c9b9438b87164dba474c3292669239e2b593fa91b7158c9fa43c787760f1a46cc39127690c9e19391fc91ab0aac9ca48d387164e6a074c62101d123362b19376918b072c99c48bb8f3e4d8244fc78f26d5224e1dd9380911f16fc9a443a587160e92145c39105150a0610982808507084c141484983e24c822bcc5610af10f3e1d883ce87ab0ec41ea42fb871e0bea113c211044d088e1088222844b0844112428d87220a3217ec38f05f90bde1c782f685eb0e3c17a4367871a0d9a24fc38b25fd0e861c583a0873f0e2c1cf439d87160e721dac3b5093d0f461d883d087a70ec41e943d787620f5a24ec3b50939128e1da84a28a03158c28045058ac61412224c56708911fae42487ea908f21244234839909220e2416c84910591f6e42487da8f9b21243e641c3913e070a43dc89f10f51f9e44f87e690db227c436483b913e223a3e5c89f0f951f6644f87d88ffb20ec3fe47bd90761ef2004c89300111f0644987c0917322ec45c486b917621aa409c8bb102521e64668878904323344104881919a2202461c8db11b1222646d888890c3236c430483191b620c240fc8db103d228e47388a28f67239c3d9488791ce221a43ec8e710f921964738864905f239c417482591ce2092459c8b3118505ee462817a90e32314438481b918a206a40cc8d510311fce46987f28f4f234c3d3487391a621ca3aec8ed0eb92396478875c915323a43ae48a791de1d72452c8eb0eb9228e472875c8b2f22942cb47f39146165a3f8c8a90b2d1fbe453859683871fc40e147eb8fe6070a3eec7ef03851ece3f581c282f71f740bd40098f6600223d7c7af00111eae3d580088f4f1e9c00447e183d215842bc889711b61f840ba819911b21c4c398889511ce20bc16d8368a8530104a054365871a0d921b4c38d06d10dae1c6836a8a07158c28144d38aca134a26ac56509a9111e2b384468897159c22544a1876a1282a13c5610aed15ce2b085728aeb15842ba540f876e503aa06c56b281947b60fa91ec825315ac09443ab84120eaa9e5c21727954f4e1de93d2a71f17ac9c7539983e64e629b4c78f26d10a163108284a84b08149ce44b58d2e12d29a1c21926854d9e1c69366a6b30ec49ac533787324cda991c55126450a4e1cc829288cb15bc23245198ad61462a05c3b7078d10961dd8424883f0eec20f441d8776107222fc56f08bd11762b7845c88c715bc231430d872e0c32188c39706210c4e1cb8312895b0ef42564371872a0dc211ec217047908e610b8238847f085c11f42c784320b1a165c219059512be1de84ae846f085c11b44df8ada137a185c39706150c3e1cb830e8d8302dc36042cf84320b3a164c21905910b3610c82cc87c7)) (q (ReplayFast.packedGroup 6 0x1b24098878703de054c3e887d50fb221f444c88cf09aa15ec37783c908ce56ce2f7840aab630634393851caa9f1e04aa755af815e02c4012546da8da0e92ad6c1750e260da2a9dc2092a7556ae3c085290af156a6293840f08d24b62ad3c6cd02660beaad2c2052b2b0d34aca55a38a86066aad0c1310d92134aacfc8291065567641888a8ab37150c673559984ba461aacbd4350e6956563ce937eab27564caca919d04b248a2acac26704c245e2ac9d01b2066096c80255918af6562cac7c82d11415636201827a82070ca4081558b865204bc36582faab131b24ac088cf113a220c2bd81b309a5561e0a184de973f14a45cf55858e225222ac1c1ef02ad560636486ea820704bcabd40ff820603fc0ef557f8a7e15042938c8eaafb14fc2a08539190555ee3c394cd83de53326c6c7130e223632abcc1ed0f0655de19683a0aaeb0e5c19f88baaae755cc5be846916b555ce23b846d1bc955c62a78588aa2302f43269510aadf2d342388da2aadb2e142388deaaad7196405f8462aa8304ccaa05545aa8a2df423a8b80aa8b11dc23c8e16aa130c5c597537b82ee14c43b648df83ca1dfc04f94e690bf07943e587e726f5053e05381e508e2537c99280d8818f04cc36681c310560be202bc5610262015c2bd40c582ea0e340f280c7032a031406487dd0faa053a063c7e30fbe1f543d980c7029d0eaea848187058d037606e885f06fe0eacaa288deaabb172c35c555b8096089a46fc47911be0de46c048df8efe1c4c39988df117219b431f86411b4605cc69043ab81ba0dfc1d595458a8a36baa1bc6592a890eae06e837901ba217c1bf8d810e2650dc6e282a51a421dfc39988e110760eac6df854f03062374410872b2ab655746aa950905721aec6d786ad24e5557618a82a51a420aac667872b068a08a45f986bb1b5e1ab408a915b05ca557415b95638522075c189555b81ba217c1bf8d810e2650dc6e282a51a421dfc39988e110760eac6df854f03060aac66794451aaa0ae4a84925b09de4c4aa84d35f2ab60b221d5c17929860eaaa4cc3ed08c9217e06e837f1b91037606e8b4d1b9231ac23c809f0a961dfc0f294991b02542415295631a4205cc6d180a70c7e527c6df8727031a0dc49af8521081a10f4224886510bd54265a68c6b03ca37243bf809f08f2539c69081732a12368aab1c09f0efe152c0f294991b020aac1528ccf1a4208a4a22829305220c541a2876b03a22fcc1b8810f056e067c3f18daf10421ab417243ab82e6368a06ed56301ba2bcc1d58373167955a60cc81b9029d0eae2a5877f07261c4c0ba873311c2235c44e87e7105e0da415c8b2f2ac22df41d5834115b6559608781e3033155860f4847529bd03761b980dcaa871c4439953e3854a19b26a6c2a518950376ab180dd27c635329ccc7d9105535361c9939907560c54277877f1a9a317c5ce8c570e2607ac097873311ba1f540a99533822a32026a6c77f03ca027ca4c8be51a9a043c097949d033d533e15c94418e2605d41b4953303310376ab180dd27c7152c2a28c808fcb0b6481140dd87264e641d5833f068255843f282ab18be2f9423c809f03ca043c03580dd2882067a3f2c2ab0efe1c4c3f28b9d08f207ac035873311c2237c3e588b901b619b4052863d299e312a3f2c2ab07260eac18a877f03ca05d423c87e527c652623f2c1e5021e01ac0cc87e30fca1f543e49543029d55863bf8c392ad233129ccd3990a7e152c64953998efe55ac0f9847b27325584ab28899112e353462f882910aa230c04f94370e6a067c0cd875505c20b6c0dc82f8aad71dfc6498d912ad30794ab3c09f293155860f9847b2732225c44d88550f925584ab28c5f013e4deaab2c7132911558623d877f05560a94ab2952118725584662556598961f8468955639702325cab183731b29558e2a5809f03ca0e4c0ba871303361f8c3ef87d5105e0da415c8d712ac2385c1d5831506820cfc60f8cf9021e01ac0ac556188ee557e3c087e0aabb1da436c86df27821472aadc6950a3955663b49343061d555e224955590d6226aaa9c2b926cd554607c82c6aa9f509caa6d4350e61552e41688e4aa93029c0528d28a9131e04a445547877a0eec28d5545817e0a5aaa1c1bf01b5550636682f8aa7f005c08f553d8d5a045c8ad486f8fd621baa9dc7a30b1154e63af87630a3e54de0e8932caa430cfc9bf87610ec65482a9ac7e9033554ce3f38836a93305d43899499033554c63ea87dcaa5f059c091552d84d219baa95c7e90e611f862a187e0aa530e3441787b306d204aca93c2b7061d54960e8851eaa471eb42cb544584520a4c148876f288954861148297288b075c1884173817e5112085c10b02e51fb609887eca9bb07f4a6e551f881219f2a8ec163007a0154045551ba86a509aa8cc1d101cd545e3ea951590820e92a7bc1e9022253dc9f5546583ea5192a89c16d06b554461ee8462aa1f222444b550d8746066ca85c7e71089531ea6383c4aa1318fc053939aa9071e54a41550780ce102aa82c87d112a15eaa81c1f9010e037a0bec17d02fe0092a80c12f02ad53fe34593c0a9fb222443354fb82ae1f1e3e380daa9f315eca7bd41902b153d68489089085a422aa79c40f10ca1122a78c6d70ef153be20794ed8c8e1122348c6910ef10a2e323828aa9d71eb43fb54e9a9d2) (q (ReplayFast.packedGroup 6 0x4f22afdc0fb095d3a0674094051cdd57ceafc95f32bea3a3aafcc56b0ade57de313841cabeb15a42b5874b0aa957ce21695f188723a12a86c7810e6906ee2a58479013e07943bf82ad03765432641cc830a5231eaa7ad4e929e957b68279107085e4412af4c53f0dd64fb4a1355e584020d3c9bf55e3842e09d2aebc48108c5561e2b0853b0d4615dc5cfd3ed0dd52e5e5cb8b9f1731531e1a28310a7a703fc9de500380a608927f9c83106d13fc67f982d905b63fc27f9cff305c6400a987c37905993f7638e85189fb3189c2104f97a9d6086a7bbc555030615727b8c5550aba3d9e0c185209ebb175402683d29eb30bfc11e4f558bae556a7a9c5d50bfd3d1e17f82ca9e531b7cac34f03806600b47f54803844a0acc40d88029ddb090c10d4ee78a0e4f4a76cc3a11d4739543754e9b8f6620f274bc703274139c60f3950c9cd31c0c35d4e55908e2342723d329044939162ea8e349c7701bc45785fc9c6b19942fe4e2f9c5e00bc0148e789c5f392401a8e2e84df17542fe40ef854a0ab45dd40459d360e5c1cc8e5501de4edc1378e471d2e39a4022803b005e38ea022c3970732178411f80170016011471a8126808b0e5c1cc85e1047e01149db824104de171416895ed1c8a3ca47768e709cd33a5c7348e47072e3b847cb930f05a23d1a74bce471d2e0b7416895ed1d453a5e74b82d32bda3b62734ce47072e0e649db824104de57a47348f030b820b7c7738e3b1d2e00bc0a684c90f7e1ee63dc83c49cd3391c7348f0385be3b8277dc08d1e4539a61cb83990bc208fc02293b7048209bc7818e6909860b7c77d4e698b823d4c7a282df1daa03247344f5385be38ea781c3970732178411f801700163c0a7a8c03b1e9b531c10d4f45805e0f143dc806e9e0706b40934e47872e0e649db826d1ec20e5c1cc93b704da3cb41378e471dba00ec12085e1047e01142e2821b0ff61eec03780d308063daa3f7c85b0fdd03be72a80ef1e033c042df85bd1dc13c067c885c51e0103be72a80ef1d353b4e41487dc9d93168c31d46818b961a02754c1312b023a8699d81529d3f0ab41528d189d271d1c31d4e63847e016413d48b38b963d42428c7470d75213e00581248f7f013403846818c7616ac35c40efabda03bc7708f472be20b5c1688f971d523d842e587471e9903beaf695e9072e0e4c4288ee71db2398c76e8ec91c7600bc02680ef1e061a0416d8e970ece09043df872b0e963bec26183c510a6213c3de88b300e21ac472ec1472bc51efe1ca83931cb903beaf488511dce57b476c8e631dba3b2471d804d005e08541d783950726579474b80ef0e8e0e1c0c88ed51da639a404680c90f4e1efc0504e63872a0e4c16a82d31e063a5c3a38e5d870e38d60d68efb087239a2428d5e9072e0e6401d8f4510a20b5c1688e5d1d26172c3a3821b0ff61fdc3e087ad1cc638d402c8ec9047e3dd47b385a52bbe1b8c9d14e359c6a3d347234e63872a0e4c1c381911cc606b4af28f71087239d2731ce631d3e3a84064808d01413d361cb83990d7e1aec2d28239047e0d44005801702493b2613595d69d273b247bb952f035a3f6421c8e929cbb0e5c1cc82410472575c2cc85a51d9e3f741308e5c9d9f1d1c35f4851abda57a47ae8ecf1eb2214412082612bae3912428c03b0436172c3fd87f710a21eb41e295df0dc61af435d868b0e8a3d4c25b8f549e8b00ecaf695e90d360b6417182df1e8a3d347ac8ea30ece090410d87fb0fee21443d683c50d56577a3b3c39707261d9aaf8cee105b23d1aaf7c04d029a01c2af6c395072e0e647d7c2c9058e169400b823e9d9f0e541cb8f4d1d9e3eba72ac5cd1ca957aea7585fca6a3002ca054fa1801e502a7a8c7490d6d395672a8e9a9de71ec442c4eed81924d5275cd35104353ace2b380ad0385395677695e90eea076c1cb83992816002c006800f004e010401f8237047e09042d185a50ba2183472a842107ee118a72ac395072e0b3caf58eb30766023c75c8e551de60fdc7d04e5587ee395275cc3f71d713bce7a883f71de53d460268395072e0b3c1078f510f521e9c1ea80f101de133c9de8f529ea31fd410d82d70b7e3d62776d5e9072a1dd40ed83970732119c231940b001600340078041047e168c2d28421059e57ac2158eb39d663bb416b8f50abd7398c73882d71cd12d665bd846916b157a61cb83992bcf17ac032823eaaa317541e74f1f89920f12786c6270c753b3e34682c89d373a6c7674f098afa157274dd5511e120b5c74d82d11e1a0b6478f95e5872e0e4c0b3870306ad578e3718356abc3175402683d4abbf17549d755dd89ae4f02aedc0fb024957662e78770aaa30e541cb82c92aa21a3474d82e31e3d1d9e3b383548ee300fca0547678ece0e5c3b883930e1a059c1a955d7872e0e64aeac059046d4f8e32093e2a72b12249ca55d3871a1c4c45155d182661b3415c831705f2234cae7c8251079529e3c681f1055a529aae6c217052512a625484deab971e84a5b55c9877a29145268a511492571e24b840f0a5a4b7a348c6950d21571636582b9063a0bdaae1c7130e655706892929305c64662adfc32f0d4a4a4a8fec2a523f9066e04f81e5033556f63cf820709221622a76c0ad29d9523620c948cab771b2409884d4ab7314a4388878103d25534a6f55b783e6029caab857aab6b) (ReplayFast.packedGroup 6 0x1ff477c8eb71e75105e12d82d71e550ed6797825b1dbd0ece6ea8dfb08e22d92086c5ef021a023c737410d809200ac1d98f130b7a04341e288530f7a0ed479084171da20b74787814d1c7e57cc3df4417876a3c84015804907663c4c08685bd078a21343d68147279a1b8c38195df06623c3a1dac2e31da10ece1d98f1b005601242b5856f07ee3c6420f8f170882374427c95f51e390ece2b6856b077a12d478595fd05b63c82086c03b1da101ce17f877703ba0a52015c049005601cc08682dd022a0ed47b2814d07650ed6afe84c5097e3f3474b8f6e876757f401b85bf1f16393425d826127763e3c37193a0841f11ac66a414d8ad215b4381816d09e90436039802b021a0b8c7cd410d80e600ac084856d0ad6132476683bd096a0ed2039c02b00e63b942648f0680e701ccafe8ef880e700ac25f8ee480570124015859d2792173c2c883ff00e500ae3b880490ada15ac01580731f4212ba039c0731cae1304b068e6080e704247f1841f077e07740e680731cda3bc477c83f701c22d4c77a4073809a148c1d88047041e16fc13081150f7e4eec3db87bd0dc61ea44588f5d07aa17f4364878505c60b7408686eb0f4e233c43d84cb09321fcc20b93a11f8100ae1d9859107ee00ac25d8ef91cae3f0c130802d009a01cc0388147029a58847b740738f6e1ea47ae8441083e3eda015c59107ee011c77f8e591f8a16fc130802d00561edc3de87a911623d7423585fc80573964026802b00e601c22c8c5911fb613047e64591898e12ec7e943b3876e15b42b584b52bfa0ecc2638f07076b0b5c7af43b39dfe3f6c16c8f568153216c3fd402b9ee6396401595ee809301242b6856f1c7101260548fb30bde0b6417182df009239f47b440a98bde38b405482d7009102a616e8f690e061a349d14073828e588202dc02d1d49011e2e885d70baa011c728805b1d02175c2ea80471ca2174478a8e9d05ae0b74024961f1ed1011e2ea85d70bde38b42ea85d7008e588c7d940498ada15bcb0e40478baa175c054961707661c0c7a78f7d005e38942e9858b0b2215a42b6855f2bfa1aec27a8fa5028e12fc07883c51096214c43987cf0f7a0ed4250811902ee011c2f985f50c6e3802023c07300e2079402480470fba1352054ce810baa175c7b4806702124f5c0a685d50bae58947d982691e9e3df40178e250b16164c2ca85690ad615bcafe93cd1f4a1b8c25f80f1078a30145fb8c031096214c42680a90f9e1ef43d6811900e2180c0bb852b00921e2c97f4f4f8baa175c7a78f691d020b7474e562585be3a727a7ce8107ce17542eb96231f661c0c2e786bd0d1a3d3c16b8e9cac470b8c74e56218ad215b438184f49d0317542eb85ef1c5b023c7404e258ada15bc71694051c49587e13580591eb158767a794051e153e962b6856f1e3650147d24e518ada15bc72894051c7d3da62b6856f1ed250147874e818ada15bc7404e7d9cce059c73e5605a6521edaaf9c24904c238fa73ece6701f2399c04795f32c0a39f274ec56d0ade3a72b0bc7032c2d390e12d82611c85586eb01808f2c2958663de885c9ce71c0c2798e77024a0b4407c8e72ac2f059c9e65615abe639f2b01c8771ccf023c73355fb85fe0b2271ac5bf04b638d2a16c7a926b14e16196934b82a63f86a2883a0811f57e40474fd18d56380a775c28910053b0e00e811e91db012c4764ebf85ca20844194ebb81f2047a75bc033111d35fe6bf82a51a192dd679b81dd0ada07342b58fb501ca033c5ba4eb1807a4f3c0924ead8bae012c12a822496eb2d945ba849716d93a962df934a9d3b175c2ea8e399da2501477547ab83ea1e3ca1683a4811f57d47e88ec31d6e023c7568ec2876715b42b785d70baa3a74a028eb0811f2ff40478ebf09f20fdc75d81dd039a15ac2b783e707fe3ac471c80e12c29023e1db808f076615b42b584b51d4a4f2425782150b4a167407580170ee24e141fb8e391d623aec0148441009a1eac42b8f5c96a711040658b529fa33f447f0843107ee10dc7da4fe19fa210e47f0486f90de112299fc86d08913f862188f829efb15b42b785d70baa3c4ca028f7c9e6b096c79a4fb38ada15bc79094051f653f467dd96111fa13f5e78e94051f513f462178f8e9d5b10e47564fc781f20b3274dc7490aa90f4e02985db07a52d5674d83a096a715b42b5856f16a6125c5aa4fbfa7da1bba3eec8810fb93eb609881ef0f023e56a0d94269d8f0cf499f405b80b64e125fec56d0ad63b1c7e883bd096a57ecafe8bfc9d8f3b1cafa8fd69d8f3b1c7f095f91f7e13e425c8f949d8f58347eb95f91f7e13e47ca84bb096e580c7634f95abf23efc0ee8569039a15ac2b78df71ba23e547e3844108e23eb4a3d8b609f2b0fdc2168f94ac2b032c2208b54ac2707340ea856b0212064c0d784f9097631eab06c7452c1958462e69428ac1f36c470182a31a6558362b4856b0aa9582e34682cc9eb71d242ac4bfd9eb63b1c16d8fe0883f15ac2b7841f083a00342cd940a815711d45fe40a9815202ac3d3560991961bbab03c8c30e5d58160208124972f2e5cb028c150a86305ab02c52b0a6e3072987c0f9261d0a2e056828aac0358042bc560390ee3e52a30d46107495806a25866eab3b1c5cace9552a8c3518442155ffa9aa1cc275cc02901923ae403955fb8ada15acafd55fd8d16)))) (q (q (ReplayFast.packedGroup 6 0x38fc9c3819ea72350149c88290a9530c74591547384ca092c8b5544d8f12463aa09d413066a0c745655413965e0c6c56d53d796122bfc9e6c46f160d4f265f883351b914e5666b846919e54e2e030823ca6434c84991d033049e404a990c267049a47928d7c26304963ffa8c7c1ed298143868d790e105b6463a97fc49702914a962a18f4c9b43370c2348da0a01b06341b84fd180ca08ea756cfff049e402a3ffc5d71d5a1ffc2fe4fa19fe240326b3c78903da3e823d7cdad1eaa37ea0bdc131025e359a089c6ab173e15ea076c6a51fa103763658ed68123037470e40698d4a1df4053856703d61bac46788c70fb221b40e195d31146054c0ab844901da0244388810f022601a40bd87aea4bb0c4c1ac521586da0b328f9c1ef0d9604bc3c3857b11321f5441488cb17ee054c16d86eaa2b3043c25a511b85722fda825d1390f7245727e9c1150d560b9a7e6c77d0d4a1baa7e1c78703de15ea7e0c2db22c10896995822490b7201442d93589f6f20a4ad34fb389de13b41ab4fa5809a3d127d0d58b2b9e0e82383c48d0e0d3e6e1d0960910813e2e86980c920953df60f68f3a9ee706b40914f6f821e3db6a0d857a9ed315ec08a941a9ecb0ddc1664f5f8d961baa7adc153037206527abc1f508ce3cea7aac1f51e753d3e0eb80de9e9b47b47a5d36d093d3cee3c79471093d3cd6457806e9e5f08149bf4f2b8e2e4fea790c10f2b693c6e24180e69e3308a47304f178d961bba78ac18d0a413c4e9f6857a9e1f02cc1484f0b913622e43334f07838a074406f4f03805e012c756960500dd3be60fc80de9deb4eac99840c78aca031a772c1ef29f1015e0f780569dbf0a94a734edb8b624c823eec1f10fb93ae612c8eb89daf1df4ac34ed18a525612766c4712b6d3ace0f495a291bf11e446f4ea58f1a51ca74ec1f129513a2e2a4953c90a71774429459583d21652742c3911d653a0605694ee9cfb05e4a614e7783e25382739c1f3295939be298944c8aef15842bb48eb872223aa736c7a126fd08b609f822c9ccf09547aa4e61826e531a72bc64d2bad394601d8f0289531b5c2544e4d83fa55c2721c1e729c938fe0f494de81d3084c07448bb872622ea24fc78f093d38f605a93949c731204a884e338ad64c8a716d215051247ea712c1c503a20392711c5d50bae47ca700d59304ae099480543d58baa0f526e8c5070845320e01e81650249300e2ee85df0ef12fde36582f896eb153ca6e4b538af25554225495f8f16565cab0495d8306147243dc76f0ed61a649f848538c46171c2db405f80be077a116c22d0621214613182692b311f76150839d271623623e7c1f90162077a3dcc4c3099245623dbc7b705ae0b8c93747b7a2a20b6488b47778eee0b6416b91408eef445417192648c37186c93a82e32235186e16c82d722b917d695282d924b904d69e3823d026a504a2f9c6910599174e2b780b503bd17460f681528b2b14aca13459392ba257c2db459183ce07c40f68ac489ff15842b28e0a89a354cc5ce44cb8996045c0878bea89972e3c08a8c64896b125c298915289430ae41724425a29a46ec17192f2883f19442db438b8f1e0e2a20bc0a708e618fc22543b5812e143c21143b18f3a579210ac207092203920eec1d1266107360f48198832707cc23895aa829b079ca2f414b8f0e56020a4c78703de5414ad040738556036a015c5ef2c3600ac03985cb1dca1d1c16e82d71eca3d2c381810d8d1a1ae2015c14b07ee0524aec810d2bfa00ac77a82dd1eda01263818850805700ac02481dd039a03840a68441083e1dcc3b285690bde3a147db80cb16c611bc33e8b74829b011c2b4856f1eba374c5a887a9019611ec4558e6d0b7e17f20a5c5ef2c0505262f796032bfa576472b8e332c1a107c72c96131ca504666418c7c821b01cc0ee81cd03aa04640a481090056052caec83f701c2390c76f810d1cda3bd471e870301964e840d78aea82973cd477241498bde399cb0b83b48233097c1348ee52bb238f2039c0730bde05240a6814b0326052403984b50b7a011c015803901e20f14429884d0f9e1eb416e85ff021a04620c9c5690ada023c7338e6d007a059473984f4829b17bcb0d802f009216f401587b92bdd052e2f78e331c7a0b740474119866a04620a4c07304be12d42de85ef1cda023c018802b01e20f1442987cf021a0cc408c410d8ad215ac0c88f5b029901ce2f7814b2c2e399c01580390b7a0f1442987cf096a03c43818149048201cc1ad8147023205b49d0819280e704340a4824102961c0c03993a10bde585c73380390b7a00ac1e288530f9e212c25a80f109420d0420b8241021a01241d8804703ba07342b5856f1cda3b6c76b8eff04ce085434284311c7a1fcc7788059080a186c0728425001a022a250c703274217bcb0b8e6704820d640a3816d0232064e721814d9cda064c77f40738d1a0bfc165801700e5052e76f814904b63cba0a4c5bd0bde052401d814b1cee023c01583c510a61ff475b8f2e8297052401d85bd0bde585c733802b1e9905267368edf0092011c2de85ef011e00c401583c5109a1eb42ff85fd0f0a214c3de884b10e61ea425a80f10d36157c711814d1c7a01347ae87bf07aa3d1431f814902961344ac080a7118e23443f588a309fe1a0c25044b58b7a57f42f78e8b011e00c401583c510a6) (ReplayFast.packedGroup 6 0xe82b84c21704e55c1e46586ecae0b07cc238857aad8b1df435196c4ae0704bc25082b905ea2072b80c54f2b795bfe20480e2adfb16942d5865aadf707b43c488d30a8a3a8c41f96f98eaa230c9d954c1821e5302b5fc5671cfa1c5cb5f54c183c653041d056f78a8e5bd60f6934b074206e442287e70ed95bce08881ed0a92234ca60c841108a1f543f394c0ade306643f4c7e927655bbe2b3812f01895bb6245953aa1eb0a2487a56eb825e1b2c75056e98332065421b843129d95b9e2348e80adcb05d43d9413f861e0c3409f823aadc71e04b6b56cd8f02043cb6656e183ae039ab6fc1312a615b760eb80e4adb71dac3b782c12da60c4a751c33b2af21a94751567f8a9259faae2c77d2db50d9615c8899112a20a441795c505120d92b6dc1e92d8d5b660ba876cadaf07bc08a853b1f295b56a0c9426ada7073c1b856d1821e0ae40a9939917ed5b3e0888ea0aa8705dcb3e9542ad9b150cb6456cb842e086418656c983c6509c44c88970faa2154a60d4c102a55b1e2a186a52cd15b16ae996c38e265b0646b8730ad7f222445456bd8bba1862b5dc549288159363c586a30a765934b5a5353825a00b49a9805aad730ca48f9441f8caa107ab5bc3292d595ad63be86a30dd55aae0a196ab1e515ace1049594a9471234a5156b18d565abe08b809f20bd4d2e0f6934aad5b04543558ea0ad571a5c1894f6f825e07bc18d8f6ead535484794534b821e4d2ab53c02f2c2d5a96114834704f15a8e18b8f54aa4308641de86970b6d231619f952104522312b50c1ef1ed1438687081b0ad3f0cbc7a6541b83de0444a0d93ea9c0304bc0f78e00a8f70fb4a3d569d82620524ac084c11ed93ede10b8f0e82b304542fb87850d560562700ce010af51bc634586bc8ddb1bc43a786ec9c03533444c824d1f6d098e70082632b255a6e005823ead1b1e04b465699830606bab4bc7132d2b1a8c398569383d22b9a5cfc7870d5614e45cf54638a7e518c4695691865e3d52b47c82517ed5a3629f8572ad17123c04280e2ad131aac3528ce6ad0f1e1c35285732c9f226444b88cb1186593ab42c1ef0a721324b1d54fd9cfa53f47404c59993647cc62c56838a42073c26f568183de04bcb1d4f5f9ebe2372b3fc7312cfb1fa40cc567b8262463ab3cc6a50d5a34c2b3bc46916a5546ea8d95c2aceb232c461960caccf1a94b3356738a8a1ab439a560d8d4a583217cc82905f159c6352966aacdf096c1219014acdb1df4abc96638d4a4ce25cfcb9f0ae547eeb3191faacd71df429f81ef2cd3553c3aa95e8a3f746f412191faaccf1df4b32541da9165072b32c53f03de5432b31c25b049e45a2b09c6a32c26598608a8154acbf099c126825922d5561e3be86a32b0d5976b098154a41f0a24907565b88d22d02b2cc78f03da14fca319578aa47548c1375657822a58eab2ac1150999594e2a89480aca31e1c352853f2c9f1bacb26c7550e592ca63be86a50e6a237446586eb2b021b2c2708b28966b2ce42348b34ac972bbc2348ae89d433a8437556498e2654a2aa5c567025e1b2caa550418a824102b23c47708da3492b22c7870af5590e3be95d285eb209417a5641803a005c060563f835a586ab1ec5791132225441482f5905e0bd41b3c28906cd538ea7180d6ac77506c2ba5387821e07ac9c39633819258cab1cc53d03d60cd43c39041019253da820c10f066a1e1c8208f6cac6f07ac087809f270d58d60a18312ac67043c71f85431132225c3ea885502a206e40e6550daa365432b18c7870d4a565a8f8c08523e13d7e4658f5eac5f150404f90c4ac5b1234a9d562b8266134aacbc5432b2e38fab14c10f022a31fab13d151019e417aaa5c2b90e261df4aa58bf6ac4b019c13b562383de15ec44b8855021e3db477281b901920652acec38f2b394fde9fb8578ac430d0c386561f83de07ac583561d8f0e33e2870c26704b243828c9c61b21c343848c991c6ac371edc8df90e505b64642b0bc04d2bc2586403741b183623e82b09c77d0fa61f6446188cf2c1b1cbc3aa86eaa3270b6c1719192ac131d8c3b7834d0e19580e42d9002abfb1aac9ea55f3828e043c26855ef8f0214eca13534fa69e055a7bec33b1ef9579620792d6abaf0c8c78b54e78f1e07d4a735041837223ba803d04104ce096c80355cf825e2fdaadbc51f0a32061c9de5041a37a09648204f4b8f1e3d2aac8c7872b2156d6a2885d0ab2307bcac855ab8f1615ea875c78b0ae5438630d90ea8eef1ddc870545b8a82516aad1c54d0a3d566623a8f54aa7b54f4137558b809a3cd41375333a6660512377c6cb06521bbaac3c5450e6947c605a848323e154c6a9881529fc307b40878fe102a9561608081dea6734ce441f533ba676055aab8c18d030a12caab4c02d00b601349a9556182ae4cec375553d91564ca4801553382860c42a88c1e32a0b043c9c34e479c8e1fd2a7cc6cb025e01a2992d32501ad400e2ed9002a42b040490a481990321fdc10d54ef83ce234aa73c5411e973d2c2bc54e5911220fa7f8c1772a6a550a0d8cff11ffa0b5c813419d833a06c40cf54e18d4a1dfc3f388e10e69537e01b821aa98f13bc1ad41b386a613cc1aa41598de2233c3ec815582b206cc0aa53f9822e4fe2a61c1e50a8638fc9c38899112e03243ea88552ad153060dc8198a95b235c39753878a86)) (q (ReplayFast.packedGroup 6 0x1f443e9887d10aa36f42c484e1038a4fa45b64dbd8a4615340cb81771b795fa6352877d03e20cbc46997e79caa5602bded2b70afa4b02bddd7bd2f7636b2bdec3352f795f963c297e4abd30d5caf44195866a1e240ca57e59d3e5eeeb8c97baafc33a7cbf08dac976f07b40f18ae696432e245e48bb916422edabf1c8c71f99351e59682a11a8d5f861508d2eafbf2d0c5b282a316295f76311863aafb711a45ae57d9863a355abebc8a32ba61c446bd57d583e65912be9c32f2c915f463658fccaf9f022413b57cd87da3ca2be5cda51d023702592c46916495c0e5898b411d022d1ab24c1f31e7555eeb818b4e837f1e1c2b096451dca55ec44a810f037e06e4572964915e95f262a0819aae4718e42db55e984f609d402c9740a08307bc3c39041169e1a94b91853f2bd2225c3aa88c30e594106b3897029a0f07bc8204195855a0a840ca8c489a0334041568d06ad8f1e1cbd696c716595f1eac28024a8c715c45a68b852ae607d43c79462af4715c45a68b852f1207d43c788d3108a2274ab9857897cb5e8c49c4b9d86fe2e743c087e106e62f92be2c1ef0f02596429f8d211b4615e444c889510f221947408dbf0306148424a8daf022a1ab42664c6b98d60a846255325a64a15e2759cd49054237323f4c7872f862e6c5f18c2102ea150c38987e91d655f0e152847b17122ee43f08bc8af830a946844d1b89d2346a7dfc7871f7d5efe0609584af7b0ab41508d2f2df6351abddc4e11a352c5e2748b16a9971504a6557b9ae165ede1518ae0ad53138458b46518ca20f64b5457b5881209cabd9c10509655ec6bd88b4d066a2b3abd8c32d065e2b6aa84c2a1062e3422680cd011aa552a6a8494a9169954261979508af5f048c89257ad98d20a9461f4b2d9b960a946914b0f96462c3c5964d01854a3402bd5c4d1173a30246118be503ca0ae4b5d4b538f022d4abd4c6a50d562da2bd3cb4d15b62bcc5c296f316cd5e960f89774af4729841508a00af432c8c5a7979f96865c54573579d838a1622bcdca5f054227fabccc95505422522bc9c55b0b115e363c4878516954d5e49982a31235341e1508d06961f0a8c5874b218d963f340ba871305724d5c463481faf1a1e1440f8ae3164e2cc459081e30a925384b6c4f5b83c6043c7ad4e17857256b26a0cd41054a385ab81cb1f05462e0a980c6a52e0536de3f3819c832b043c9a581b903292db668d8b1796da2c5a69acd352f25346e68d82a5054236da69ad301055a5e6268dcd1b055a34d2bc9d79316f52db65a282a316d95e465f782a117854f0e6a082a11b892f1e5f982a1178d4c066e182a11a7d3516bc893011b920a846a25301a6024f0abc8d79117015e5e5e982a5176d307e60f8bc7054a2b6a077d79701de2b3c1518ac8af330a9468e569383ea5a4abcbcbf115b20a845e25795978630641528ad6af272c641518b48af234c045a6532b85064cac80157738ede5d6c187977327e15e3e9bf81c706215e365c08af117065bac596578b9c2e38742a18c96af132df45c2854315e534e65b98e11054a34e22eec0870bb95e1eb6e8312ad071dac3b79682af0b5c44191894cae53314c6b797291ad55e0e3be8dc6af0329841908a20aeff10b421c90beaefb014c401551b8a86546ab81c10f0e265c0abbdc5cb0c7556163ba877301fa5612bbcc78d07415dde187826b06255dd63c483a08bbb177433a80e28bbb038c31184830cb617742f28276aee7008c16657718a82043cb64576f8bc60f8abb6c2a31a855d962a09764aed702d422f57618f0e1e246e155f38246586a268d5f309a13e6e3c48f9aa7934f241979760a6ab01340169354aed30cd4ae2576783ea07a40f78b8eae9b5d3463354c98a825322bb2c78b2d913d3e0e38f4eaec30cb4bb08c1eae9f1664ba757639b5e0a8c698576197e60a8c5e355f3abe6045c604575f8d561a94605575d98320a8c5e157279b8e319c5f797271b755d6e1168edaadc3071cb70575983c65d5e0879440aeab2fbc0f18c66aea704c49a55751ae16542c0cf4da19b4211d42358d9eae9b5d34648574f8b36196aba6c2a3188d06560f3970b2a160652ba5cdab1b8e3a2c63357418eea1dac3b987632e815d26314842095ff11dc2348afeae8f002c00680c086db04041b682c6ae8b0ae4aa05743881613a41f15741a78e08fab9fc3c32e7b0f049fa573b8d96596c5cf8b42ae7305a40ef5737aa1e39f2b9ad4352b8554660e29518ae6703ec08f42c58046008416293f09ad304c40978d68ae6329642348a44ae5f4e9435c572d83de5cae19a9668ae53078cb93c10f2de13c561de83bb14a23c5451357258432293c8068a24ae471df429f9426ae430cec2a08f4cae3f1e04b6456dd838e5b72b8ec33b2de55c6e252887aadd7043c0f1877d0d4a5baa795c5611e56165278dc0b5010e3c6ab78c7110a6e05dcb7856698d4a1e1cb344d1788de345a9f4d5a1092a04a49f4571982621b2419a96acae2f1df4b0657158efa5c52628c10f022a3142b8ac1e302225a3e35196ea903f04bcb47971515ca2bac5fb86ab022a209c40f84a0ae2b5a3c15c8ae4ad1f078c09786cb021e5ab40a98b370fa20ae4b47571385fe586ab88c9550652282a7dfd6450d923efaab1c2170432558ab87c7810a7654329ccd3992b4d5c3610f95a6a7334e64ac1570b83ce) (q (ReplayFast.packedGroup 6 0x67c2ee876f15e62e14bc4810f2e3e0c54a09937f06e6071ca93876c833f024432685dd0fc62cfcbc885dd012219343b587e3167e4f0cbc187e917c61a940f5833518ce043c7548db504161dd43b996eb1a0a050cb93809f033e5d2404b809503bd2f8e1508c472e3a34b25bdc63d089611241e4840d2d052cfe3b585dd012219343f1863d167e1e1c5bd980517c62fa45c780a708e21a943f08e3f2b722f6444a8bed10ca0634224840d2965089e029822697c70cbc15097a517122ef44228471113a38fa5bdc5dd012219343f18b3f16f62f8c35281230d76132c2ae853f22b52f8e6d28c6d08e258e46d84b7b88ee5f4a59fd767178e31ac7598b3f2ade58cca824b3f8a861e04087832d2ea2033ca6147e38fc62d245be8ad716fe2bbcb8e8b628fc75ec4bb387e3159e2b1456e8ad111a6211444e84691c7d1f8e3f18aed95ce2d3cae28b4c8fc71e3c1d08845113a5e8c7be97db0fc6592a3f4cdc70542350a0cacd570542342a048c091070a06542ee809106fe03bc6a287e915da351c3be81eb2f752c46098933b2b012bb61bf81eb2fca35123f4c5dd01220dfc07781951a8a34d43f48d47279259c23f4c1eb06fe0ab423d8b2d2c8a226444b88cb11860cd4b268e9e832b02441c285dd01220dfcbd88d452f1a03bcabd86a5032a34d41bc87e916962cecabc8713107e230c398854516c91fa66a2957b0d4a5e3440f87130e5e1a94bc688dd11965604b54419586fe410407740918bba1dac3b1876f0122065419f937f285e0dcc1c081e1038a071c18782b726922bb45888c1f2f2a1e1c3f497c3019e2e6c5f187e118412c465888b3f16f60a9464c8c5d19221a94389954f0a4614a428e8c8a96f7311c62683352cd2148c294851d18892cfe6a68c9696232c4459f810f16f6363c70c94412de2148c28e8d3896f70cd43c38c54967f0a9419a810f167e350c68886a51d7e56b259fc3350f0a11ecb114b119a82043c5888d95289a3872588c2a50f1611ec68987e11a912bb65768c1f158a2b3456e97950d4a1c4c2a1954e95db2bb43b68b1117065da45bd4aed95e62bd457783352cd2148c294851d15d92c463b68785066a043c58885230a3a2cfc5bf96f116e52cfeb66852b16f12c8659f976916712c46b648b7f28822ce23b6cb3d170a5e24bab41958bba1d8c6a280ef0eda2c445908195024636b4bd68cff021e027c2a38dbd187933fe19a8d352ec253dc069963898ab11dcb114195964217740778d450eda0cd43c482a118923f84064819496431774077876d055a5eb40878b2102463a7c23c809f0a8e30f682b857d20b52c860878d450f0a0cd469a847b1dca03246834b118bba03bc3b68d451622351c3528b212f5a048c35d96af1b592c861508c492e3a34ba588cd45055a2cb4bd686a502461aecb578e9e8ce3152433847e38efa4dca3b6c5dd01de3514bc697b10eda2d2c57896f716c91db62ee8b112f6203bc5db8d450482209c087837b103e05d461e8b4316421f8c2a3876c96431aac3ea88211196054c0aa8b211fa530f62ee8241104e03bcbd88d452f1a5ee415188411042232c58a86ab1fa64d2c7f08b21a6a61bb2588c5dd01de3514abd97b116222d2c578971d16c92c463528bb72f1a209c087979f2fd653840cc81b902a63a84b7c87d2904f5edc573481f96222cca048c5dd0c7a34041b98381103e02444139797071e1b2c18e8b2117362f8c61082b90e261df4b684b21863a0a945904827904e30f462a8d730d4a048c35d96af1abd30f60f582a5187a33fc68581751a061524a70876c904f18f41c783290d9634546b88c9918ba1df415c87132b9e209c4148831114a06f41b44d7186520be46cb97151b110be6087812f06520be268ac12f0d960ca40f58785054a3454b568c429a2b0a9419496eb025e0ca468a810f05f30ae40ba80c52b9e1d647f988268123307c04897c11ae102460f5839b05f20a9464b80911b2a3874087820905725136bc5944085f304bc18d8d131896352415c810f2b5a0314419875b05f1207e31e9413289a207c56c8acb158a2b3456e8785071e1b2c15c87132da356b44198831105222a40e08bf6a6032dfc59c8aef26022c6240fd44d2826207aae8c1e3025e5b4459f544d983e2cbc5798b3d170a078c08782b92d762d9a680c5dd1a8a03bc58795d1289a0dec0f5812f06523404bd6810f02a61f4441295cf057235faa26d5d10bba03bc6a28b0f03d651346808b2caba317740778b0f1a8a57441bd8bb7025e0ca46808ae72da22ccaae8cb0f2f1a5744abd579f854659b42a58ae0aba31b2c1948ea32f3d51363be86cb06523a8cb7597ac9a031b2c1948f9b0bde04bc194944d1ace019c10e97f8961f34045874d37858e005cbdf4d09854207c47598d091a26574469b580597920a845fa54818a9e5202c01cda51a4611b4be557ffaffe24bac00cb4916fe5ec4b7dd6fb16c55ffe52a82a113ed5ff636595d3107a5dd2bfdc93113f20a8452c57f986ae09e2bc1c7892f055fde05380a51a4934166a882a11a095fd69e18b7cafe71c4c59c5751821e5d42b93c54b1b8d067e6e3810f2e4e067c3f388e129664ecc0c687131af95fc662696fb188537e62a585350a8e37e2bf7c52d2d7d5fb613d830504ed5fae2a58ae6a7d311b46f14dbd88f20cd406981eb08ce0654bd6810f02aa) (ReplayFast.packedGroup 6 0x17743b686752a76148c59495d116611db60f18b1d170a2d6c5978b3d072202b42b3812f02ea187e15c81c3106e56b2172c0910c9a1774172861f18d619d43b68c6d18c61a9423681230d76132c8a8476d86760a84bf8461f95ce2bcc57a97b12af21e24225c8412cea20fa172c0910cea19cc30f87e108960b940f180c50c9619243b58763021e5bc41c3835d2bd25c9478a876c903b06342ad4817a13e032481647e188960b942a5966c8edb16dc1608371038a0634bc942e585ca112c06280910c9a1db46d2810f0916027c236812320ad1db619d87892e16210442287d50fce3f840648f5a8d3f103c85c42e58896078c048864b0c921774bd8869f0efa187c172891b123a16dc352810f2de23aa45a38b45094a5e8435d887b05820e1a172d7b103c619343b5971d11a621143f3886d070e24941728219123e243c1b8810f02e25ba2172c1e311a62104410971d0efa192c32485b70d4a043cba982e52de20adc5af86bb2e362d8234fc5dd2f62112c0f180910c96192449d8b4f127a1e24bba810f2ea621044228b7110421f9c30f85b70d765ea45b482e526f60adcb8d8b788c3f18d4048444b812217743b5876f17ca112cbcd861f062a4c4c1c3863527e20b04b69830e8c3f024406285dd0c9a06fc225846d2f36067c5f2876b070e122c31a93f10c3e0b041b8809f0a9606342ad90c48c3f0d5c04f909e88971774bd885dd2f4d06fe5ad8d290542368a0cfceb317090316048864d0bba067c0df80c518362b5c5cc8bfb17865fdc0f2856707220dcc60e8b990ed61d8c31e876f17c205d438982b517a20cfc9bf9529038a071c46b830f27664d24291851d172d0ad6389877d0d960ae445488312b5903160df819f0122193430f97f70d3e03142258335056a11b463842b58122112c30f819f037e1a7c32697f7018a11b415a444b8122067c0df861f0c9a5fdc34f80c50ec618f43b7844b18e2311c4ce899907220cd4352876d18a60cfc9bf8373038e0c3c9a48069190a137c1f686bb252501a619a86c9026201a23b6c3350c9a31c44cc899d0c7a53e2225c091033e06fc30f864d2fee1a7c06283350122067c0df861f0d3e1934bfb80c50efa07ac3b1863d0ede0ad408786a51d521db419f937f06e6071c18782b726920b94411881d10da20bc22595ad07923ca46c5476d8122067c0df861f0d3e1934bfb80c50efa07ac15a810f0d4a3aa432586492dd65ca46b2876d16f621a443387d510aa3d6c06481548edb285c50c84a529690ad63be81eb0ec61dac08786a51d525bc46ed8de12dd6356419f937f268e0dcc0e282b726920ad46c140c583d619346498de50eda11b4062476d821e1dac3b1876f062a0c6c9bf8d6d06e607140e38d91061e0adc9a494410a4614dc28e8e12818b19346f285670ec6043c0f5876f0eda0cfc9bf8373038e364418781750e26031415b934906d204c4a2088371c1614dc4368b7b1c251db63268de50ace043c6b6812f018a0dcc6c8469f8c9a386c64a8de7066a159c3b6846d0d3d1db608783351ade04bc06283731b251a7e6f38567192a1d8c087876f067e4dfc1b981c71b260c3c06293490262383479483ed2f5d187e0df819f0bba2df45bf8aef0efa0cd408786a503c65bc47548b7316d6187c59583732601187e0f1810f0ec61dac19f937f268e0dcc0e282b726922c8415ad4410a4614720dfc19f012206fc15a861f0d3e11dc3c087630c9a1dac31e876f0fc22e4435297051d9a1db444b840d062a0c74461937f17160dcc0e281c7171a0c3c38993490e6214845cb476d8d4a029c3c0863d2e0a226444a88cb10ca052c7e6844b172a1b2c1e48b8b067e3ca43b693468fc31e043b1876b0c7a1dbc71f889510ca1a943f095b9102e029c224840d2b8a0c5418e937f06e607140e38bdf17960c3c9a48520902f0dcc5ed469f88ee2e7230fc2b50ec60244326865d0ed618f43b78c2317922ffc23b878707220294b828ecd0c3e22542068315063a20bc9bf869f17ad187e3c3896f12e61d8c120876b0c7a1dbcb828ecd112a1034417861f17ae0cfc9bf869f86e607140e38be7061e0adc9a493670a42305a30fc7872e0a2254432844b1132232c76685610d963c5c45186eb0baa187c34f86a92a450ad6048864d0bba2b1456d8add15a21e1c23487e106e62b320dfc1bf056a205c23b878703de591444c88971196230c19a960c902f0ad43c381bf03de1d8c0cf80910c9a1dac31e876f08ee591440b889518ee20bc7668335081a316419f937f06e607140e38c61061e0adc9a493670a42323a40bc2b50f0e06fc19a96228edb0dcc9a442b5837e07bc3b1819f012219343b5863d0ede0ad43c08477270e31d42bd8ecd0eda22542068315063620bc9bf8c5706e607140e38c5f061e0adc9a493670a4232323b6c64d0ec64e1c63a87810ed618f4766840d081e32343b6812f18ae0cfca5981c526fd1db6b718c80856b19342ee8c9b2ada0dcc6cc81ef013e532a0dfc19f07360244326865d0bba090415a88170f521db458f976915c22ba405686a52c960cd43c381ef0c7a1dbcb2291f31132225457188cb10ca0cfcac086ed089657841b981be963f193458f8af516ba043c05697db066a1e1c0f7863d0ede59148f98f6d112a2cc4095813110ca0cfc1878b7108960f241b987e3a6923ca23b6c1ef0ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c698967905f1065635281951a96353c38982f8832b1e1c2b080dd15c235e2089c78703e61d8ca5b819508ee5f6436581131b6120c623b8f5485fb0bf46848db9026635520c9c76b0c7a15843c38831149a291478a8a6513ca1b24388819307224fea418c2a1140a5fa44f847e18fc2234a17ac63d0ede137c1e48daf0a762d4a0dcc83d105e06e417a43678f0e3c4c0a542fdafea067c27f8d090f0236046908db91aaa0e3438982b90d9a2294454882910620d9c17e4ae18e2620b2227c629089e107256ac175159311dc3aa4a579afe1c4c26888e59d3e36b2416c38d0d960c7415c88e5105a20e4529cbf7037306e41b4499d85420ab419795c5189125ce6a382ad1659209e2ee8763012252dc69a881f104655ec1c285dd01221d8ca5b8d45018a1db40ba93f92fbd208e2ee8763012252dc0628d351a8a1c4c411882711ae4ecc29d8b42904f1d8ca5b80c50f0e158431e95d30d922c5a411c763296e031438981f509a25f7a40fc5dd0ec60244a5b837b2af60de46a286a51a6a1e1cb49876d0a8654323b6c82715e11d560f9876c89a31a8c17cc53b2a9d031640f8b3a8123024432680c506fe1d541c28973133a60145e384d10efa19d4a6e8b750a46208c35282f90e6a2384471883b108e294c73e8bec94a707c419788d2933b25cc06280910eaa0e141bf864d0c9217744ce86750c6a2dd420e86bb14ae294c0f58ac908da1a9496e90c9019210bc8218771256d2b263be8d9b2e3213846ce4a539b4a36c45298dc094af1aec0cf81bf08da36bc6df86ad159126764b980c501221d541c2864d0c920a8433a94dd16ea148c20e86bb133a59b452b4ac9881e4b7252bcd2b1a7a34cc529c46d081e1aac96e499d818a02443aa867529ba148c5ba897305420e141bf864d0bba067c0df8d3b104620746894999a9ca39f24b9c0c501221d541c2837f0c9a17744b98add159e2b4433a94dd16ea148c56a881d10462b324b9c0c501221d541c2837f0c9a17744b98b4f16822d343be867529ba2dd42918b43168e1a8c388872d11c220ec73e8823166525ce06280910eaa0e142ee89730cea5374291966d0f1207b45b4971909c22dc24b9c0c501221d541c2837f0c9a17740cf81bf0cea53745ba852316ee20744118b3c903b1e0c73e94792b851d56062837f0122193432586490ed618dc31a8755103a60145e384d12f321df44cc895317762fbc2db81f308ee14fc2bc889510ca3a04a768bed081a25ca4ccc37f09a2029c5e3877d2f321dac31e82a103e2251c5e196470b6e14fc2bc889510ca1124206840f12e62f0240ec755012218d431b80c506fe193432586490bba1dac31e8999103a5fd4bfd97ff0fd25e0c68e8a5314ae367c2db839108da208c35280691afa36d4389872f11c221b474094ed1b7610342528f66903b26643aa81eb012218dc062837f0c9a11dc40e96451132225443c8865133a0cd40f59645112e230c44c88cb2ca126663aa80910c6e03141bf85dd13325fd43f4978310462b824ccc7550122193415096470c6e266440e4755812218d431b80c506fe193432586490bba1dac3aa8add159e2b5c4828ac915b62b44481853f0efa07d423485b70af2225443294ed1d02103456a89739ece129427a4755812218d4062837f0c9a192c32485dd0ed61d545a48b13168224745a6891b03de596cb2285b7112a2194b8194ed081a3d9c24a84a502922d123aac0910c6e03141bf864d0bba5ec445d87552df62dfa3aac9730bba024432680c506fe18dcbd888bb0f1207b4bed88d30d4a3a8c41f87552c0d25ce2ee80910c9a03141bf86372f6225cc45d4ae788d22482572c5451b552b8635282a12af2344441f87132c0d26763c3876b0c7a600c6d281831d9a1034290851f092a148c6d886ab2ca9266619d9648903b07ac062837f012219342ee876b0c7a5fd423b819f037e552440e87810a7e1034aab857892e75ec47aa980092df4cfc42248bba8c65fd2411c37901892076bfa84772f8a067a062c0c50c6e02423b6c09f28b50b9604f9050856b2c4cb4f8b18818b024432685dd018a0b9415a848b0eda55d4104837310461aec091881d2ebe586c4b780cf21320b5c839481daf562f523b6c635091660145e384d10eda1a9404f854b08da43148648387103a5cba434c54b26711f8672a8fcc8edb2e3c1508b8889a32ef41508be885f32f641508bb8856b0b9406280910c9a177431e8ac515922b6c56e8ad10722159c17c957515960dcc15a8acc85f30b942ee8adb15ba1df45628acf0b22152cbd8966311a50b96062809105ca55d445d83150eda134417c877d091654ec352852312de1cd47af8c5085f30be42ee80910c9a0b94062957504120dcc411876d10d231da268c2f90eda07ac04880c505ca22ec18a83732aea312c64d8c5718be04bc15c871305ea1f44268815285f31774048864d05ca0314aba820906e6208c3b687e105f2043c352848b12df048c35d962685f30dccaba82f910d3122c09186bb08da586a411c2c7003a34da17ccd5b05f236123f0c76d0122031417288bb062a0dccaba864d021e1f842708d6903d6054c3e9809f0a96521a3f0c10f1bd635d4b778d988edb024406282e511760c541b995750c9a177431e876d15e62b8457a8ae915c62b941c8954a8edb024406282e511760c541b995750c9a) (ReplayFast.packedGroup 6 0x36845f2820e95c32b8460b4c4d807e503a625c15728a20e72622c059164930f621690b8984714d42a08df68a2b025c28a818e984313048554c1fa0da109c8354c17a5f612fc8ae4bffa73a2c92570c4bd09922b84124915497db2b8458bcb1721d92b8625e84c921cd1d56570875524a12f9e849824920e92f961548a7708d22aba5f1c437087248c2107d39508ea083a5f0cbe1221e130c8824be1898e131491c4bdf85360aa46974bdba302492c12491d297b30a6c6934bd7891e038a5e8c33918352f2eadb8fd9003a4ef4a064bc9891a038a5e3c1111783103c5dec49722892eee3c5931721d52ee605980de8bcb179411c48bb91760a6c1548d3e966b1884a1580e886cb1e2c1b24a57966a295a5cecca129da331a5cacbaf1eaa2e9a454c8a919952e465d88ba705462e825c7cb450fd12e363c58f0b0af12e2e79484f49713406c914825523992dee0f7963a968f51bc5a2d4570cd92d06a068fd8967f130c25b904696771dd43b993d2963f0a2458f4b35acbe59bc7564b33994a33241518ce2965f17048e34b2d8e16102a594d11f225a12f4893425d84ba403a591cb291646402c7ff825320092c8e591825f048a4052591cb2320652ca6594826904a209748b54b299652458c12a919c9653098412391e4964b179411d4b238492404a590d3770b86171491c4b1f84aa3c0a58ecb1d099212fc94b4b1da506130493e421180a6084404993f496332c647fb8ff9097a3ff258ccb19099212fc8234b19a076130481b4b17897e470a52bcb132042295c8004b13962650c48af4b1384c2091c8ea4af5a042097c8004ae1a4a21304264923294af0984124900e933b469486f84c12355239614f8bba9177370c14f8d1c915333cc1518ca6914b16fc476486984325f1a413c6972f6506fe0df8826906305d47384827aece5d52411c1f503da258a062c76d0189207e8a984bd226d07360bb852b03991fa63c683a48edb5e1419d97108cdb1e343364755a6de442a335d0eb289619aa372d47126d119a6407828c8bbb1e2ca294365a62e15d217ec1f505f31e3ca3442f58f1a19a20dfd76703da079c5cc419f8f1a463a0cac5331039064e389818982ea59f439941398166540a089c187296503762ed977c818b5e044b64091ae9e5f7203ec09109de188c3b18091296e17743b780c50c96193433986750c6e18d40c480dd068a52acb6582b72a42044c03e81392ff65e0c3f497f727e21a34160975b0d4a064c06780d301123fba0c9c6a52b7e367c6be8713115252b209cc091018a19cc06e834500fa044c3b7864d026e18d4311864b2956548427496cb031218dc3b194b708ee043409c977301121b9203ec07d04f504e61ae82c1032616da089c091018a03743b78635068a52acb6581890c6e1d8ca5b85dd17ca4fc416082f881bb06240628763012252dc2ee813901ba044c18e8d04822718dc3b194b701ba0cbcbec877d03e611dc18e9631189e14fc1bc85792e6a352a06ec6350c6e19343b194b70c7a0374bfd97ff2f061fa468293f10d4a1b2c0898d9f0ace06545708d7c832b19343b194b71b3e11b431b867506f2319c0f29727013e3fc48648dbb031a4e92089c763296e18dc3f4864d0c7a0a840f888d31a4a20f42b387352ba6311c1bc8d1081bb18dc3b194b70c7a07cc23b8831022658c406e83790329037662780dd18c904e604880c5031218dc3b194b70bba5fd40cf847703e614fc3c085791142211c09c950911a504e62ee80c50c9a1d8c04894b7037e0624aa4863d2fea11dc31b819f0f0214fc0f98579112a2194224840f081a5e6c31a8be527e21dac6df813905fa0de42ae949a827304e425282f4831303143398091011206241a2827a8313062406286370c9a1d8c04894b70bba18f4a5483652f062dfc5ab8b4916561a942b3873515de0de45708b388e6b21a4b8543658c9a1d8ca5b83652e762c8a1b2c7870ac218dc3268763296e18f40fa836506f23d54bed8b2511a61b2c41e95d316690d963c3864d093e20fc4618af52fb61a9429f87348313031431a86370c9a1d8c04894b70bba1dbc5f297f5126e55cc0cf88bb169a4fc40fa853f062a52a4a4494ab0e260b0459e40c58c461d8c04894b70bba1dbc6a28d350f0e062406283451cc252ac117865b104e0d9431c84770ca20e145b6876d065e35fc3aa97ac8edb07cc79d83670d5623921b2cd3503e635144b986a501120ad4452832f14ad0ad62e5810c845b10bc94440c5831217743b18091296e34d46a28b0f018a11dc18e81f30f0e3cec2bd8d7f11320ae441495411a3503162ee8763012252dc0c48d45104655ec0628b0f070a34d43c396930eda05d42a082b506ca509a0c4c5dd0ec60244a5b93070c461dd43b9876f103e0d147308137295608b416096cb045e0afc429865b04f601f4012818901725ce240fc0910bba1d8ca5b8d3506f22c3c6a2881f06f60c744b981f3133a5b1a454c76b0c7a20bc4329367089222a46dd475582ea1d5257ad6931e75128641084a08dcb19343b5863d0ac207cc3c3969115ea1a947c588a50dca15ec44a88652ba634346bb839129da5f5c454c40d11512bd63c381f30c9a1dac31e8d231b4a15ec7668895081a2194be588a983161482452d0350192429217cd7f5033e07cc17c82a11b021c4c6d7853b0d5a553a17cc1f31a26)) (q (ReplayFast.packedGroup 6 0x143431380411d6621c423384e909ce215c287850d0a0e0eec3a985650ac20f64794956b1cae075c26f86d70db616dc008820d04322ac447f896313ee285c1e383710d4e1a744748f251ef628cc110935904fa1fba42bc0411d66108400683c71f2638ac1dd85670abe158453887d926891bbe28384e10ddd1f662ef86d70b6d1bbe27385670ac2374c0208871036e07043a98dfd09d20f646028f291aba1bbc19488cf118e1f64412815305b62fda23ec5630aca37b2020c04108f91dc631385b680833acc4388041281658443b8802707ce38c443a84c1098e215a718ce951cc9215e759940b001a584442b887090eb159471b8e991d5e0984065961690af39ac21582e31d823af47638eb480833acc4388e31281600340138041007e0f9c42b849d10ea3afc42e87bd1cd60b8c7328e37019601349a64e6b9cd63bdc77e842b1d8e3bba43acfa71cfe3e8c2158ec71f39215e43a88571d7e3abc1718ee89c633acc718940a9d2b0b8c7354e31808221c471884371cc938c617184371cd511f623e8871086a10cc2138f130c4e16ec7468e951d1212f4776849d005e38c443a4e958a0e3744006801d012a025c70f855f1e0612bc26484db1cca077c0b08e949c6338c442b8ebe9e2710d47414e319cfe0fcc7184f0b89c20f8a771c0f902493ace2e68eb30b8e3e4c23ecee31cf63ccc2b385610cca3adc067847c9dcf034c7994eb390e23acc773859d0b7210cc77e803b1dda3f2c78595dd05c63b02785c03b1f4e3afc42e87fd111e3cf2773c4351cd621c42ce85b900763bb421a842705c63a247328ee71d053c1628384271f793c0e2b185650ac237b42708df69ddb12f47764eb3886a3aca776c3c5287e1272759c5c71d2112762b185650cfe127274ac1a92e65397e07d8c8290e3397c4388f989cbf0ff41ff8e5f1fbe0f9c7598fb110ba01343de8f051d2a0984751c0cb1d453b1e3138dd09d7f159c2b295509d6715941ff83e71cbe57847d84871886a3a5223ec47d10e21fe2756c5c51dd93a8e014806e9d431ff402d4e738a8639ca74fc78b0af12cd61098b349ceb07d47a54e618a9a54ea35ac2051e351ace35986b5083d39561cb86d50ef1386e31794b49c2307ac0358ec68c1f193c68246058c1e18142db4deb8da61c326e5c79f0c9a16240e484629b834c0c11f4ca98f42193c6548d909b2b365417182d9222536f683782d9212d365686f82db2319360e34882c899530ff4654942f0c9e15a43d083930b4618943bc8293266218541838dbc99531854a17864f0f425bb42be931f195210243a5870b1b2a360cae68569072613bc3038f731b7e16dc348868f1b821ab435293e7036137066e08b69181636e46734dc18eaa2c64b0d86ab01a62e126dfcdbf15221aac5614dbf8d5a1a945474dbd817608f205bc0b7084136e603581b08d1f1a4c34787789b471b5c3bc869309bd367625c91a49b3312f48e04d97898613248744d9587261e842b4864f0d0e50bc38193a29b273f6405bc0b72661360e3d08d830c9e3646245867c9b0b4304868842d21610ac675b825b0ff2206c1584d839b06193ca1782870cba0e6c24584ef081218541fe83f10c0e54ecab58f7305264cc405b80bb1fb23d646c291bf2356109c8db4d859b0a362689d82d724c136162e281b1005a096440cc81905610dae3be871306d64c6c3984d83a85e193c3d0848b2a7619f474b83fd1aff4254926843524711a1e34486870ef135f60f887892fce0e926bbc7810a761ab43898d75aa9a15ca6b9c0ad288535c6323821f11b135be36886cf0b6d353619b8d4c9ad318c4b914d5783e2355a6afc1f1014e1e3431f84730f99356e10387a326fd0d261a494909aaf51b406d4d5586a209d23f4c2ad0fd1353603582a72b0651449b44d4b82621b243c483a510821f5444088cb0ba2568426086ea9a931e747974d418f1635026a3c3d92ad535060f9847b0af534fe19d93689a7b413416d90649a773dac73a84351ec134e610f82fa895712ac2904d37865a3f82654c0b3042931866948ca916120a846664c5fafc25f7a129cc5f18c2097c129915e9a0f18fc68345e78bce1de2693d6891a4d34ae06590949a5334a415682a315ed34a665082a515f905fe08e811b073250240ef817f29a50a5eae680252812016414b4d2799ca1ab467e4d25999e2c2c1568cf89a3b090c12b91e49a37085c14b4d1783e22d1a68ac1f1074505be09b816e982f305c9614be197c248d492a84c92219344e23994a698bf48a462f91789a2348d492784bf221934363c195ff2af122fe3c688bf108e0e7a372c1f50dc9342e189830d1a1304dc1ad402b80562ff2683c78d29420e7a682c6131a031e6433e46f98b8e168c31286f90c3133fe3c581e92c01326e6128c37054630aa64cc5cd0c75325e3c587811b95324e14f8d169177384470c8537192122a645d88a8991b48dc849842f2489237e15288de90ff149443f4bb783d62eda645c71d2b45320619495ce98ef1b7cb554c758c8e52f2636c71d2ca531ae36f9532895317ac7e8413d827a12a2437c56710dd319e1dd95c898c34754122918698bf09248e64c5d866e0ce46044c4f8cb20eec627974898b3081c2c44c57887210cc84f450b886610a4917418f8a16063a62aca9b154e125c5464c518c521072627c01f27552f6e8fd8bda97cb) (q (ReplayFast.packedGroup 6 0x1bbe27786b38ac615946d9833b1819173e19188dd11965ad227fc6890d16257222dc4ff08b6143e37186bb000113fe3a3800088b7173c2b0845b0aca143c60784f309fd143e22d85cf09fe158c2b085651c0a00043778c85022a143c7068e3329fe3884359450f8e5615942e7856108b6000427f81150dde32142b18e0510b21afc287855f0d121a2c343895d035a3882377c5650ac21bbc6da8393022206440a3869b0eb206f40db875302461acc4398e0c8d6715942b08a95152e158c702855f0e3a1acc72a87791aca1bd418d8ea68ddf04440c881470aca158454a8a970ac638143ac855f037a06dc3a986ef1c1a1c743598123065a388475386f50ef1173e22d800108ce173a378d52b03351bbe34d88728b9f13bc2b1856509da381c6088e4d190e151c08885cf0a9a162476081c529fe04a22e7c565190e304434d8759037a06dc3a988731c1d116e22d85cf09c2158c2b084e71c25173e23385610ea607040db85630eb6000422d84e107b2136c27480010eb6158c0db81c10ea6158460a88710dc61bc479444db8d36173c2e4840b09d2019c3778c1488b7136c22d887509b2116c26d88750da61da40ed855f00021a1c0e888b30a3921d60ed81d70abe119c3bc83d909be144c22e445b8ede136c0eb845b09be000434583bd016a1384326856110b221d2377c3352ac1136e27388cf0dde119c1f0800107b2117c23184db0b4216cc35e44db8002136c22a868b0ee1136e38e8001039e136c3a4851c919f000427386ba91832c1c23c8cf290e71524a9586708ddf119ca3a88c100021a6c3ad8563036e07043a9856108ce0eec27084e909ce0f644398aa11c2630542318827083e173c2e4840b00ce1bbcab043e18caa0f8423148c180021d6c2b181b703821d4c2b0868b10e7138427484e707b230547098f2910e35adc6b547718776172c3b848598b960002427c1870049182ea6b83a08007542c1d0400190e2158c2b285610006182c0008e0509ce21ca33fc45d08be1dbc020c1d709bd0006000804110e2119c33f884f11d2117422f876b03a21482427c67f0002119c42c845d08ce000433f88592ed60ef40018eb30ac2193442784a510eb107c5568479125d213e2b28561109e382242cc60b008221c41f883e71f26130c7828fd4909f15942b084672ed611e45b547d98e3a14823d8c1112d751c8e22e845f0ed6549238fc5190a361daca9b46d7831a52ea33fc00310e2182c2b285610ace376c27386ab1bc9182e00180011d66119c30585670ac615846e98a871bee2a241ec83d12d06129420f460b8006128e2b285611bdd000e27684e110e2158c2b280031c0e1aac23e449d8f2a128a001c001000612743058f8108663ee2305c42708523e3224ec001008219fa001c4e10002010443880030a9a1274305867f87fa3a442158fbc8c1700040208eb308ce3e4c1f8845d0a1f1934bee44a38a9a5e74645449d886a109c74143d188ba4cb426b83e103a2065c2904221ad0611720cbc71f0e4616da000c0010082065c1108433086e0ff473d422187fa00047c684351d19065e7ea84371d2103ae3cc86050cf901b62b285610ace13b46ed4007816a118a000c22100823acc43884671182141c474850f0006000471e86110c2a001c2b285611bde2d7c6f98cdd09de01b460040078a0e143c30a861111d2000c71e85650ac2001c3558e0a800f148c2b284ef0a9a153c43a80070d4633b4609806d80d60cf43ec4007837a06dc0e08565190e30446758111013e065c03594548007159c2b285611bb613b42a68dcf1bba1a8c6ef400188ce21c475980411182141c28783fd00021b5c7c4400188ce21c402088c10a0e23a4ab58eb30a1e10241fe850d0442158c2af85650cfe0f44000885d10b21ef43d8849d094612f42608003000e03ac7158e4b1d563b9c036806f028e213c3058c030afe13d2427c2410812392c30c884f0e163c441288f62909f186411d84f3109d0f467bd88cf1c9d00062b38565079e0f442c58001009a3bb4725450f91d2159c2b28fab1f9e143c1ff8f930b8212f4776849d00022dba287cfcf11d23eac2b385650816396c287804d093a2dbe77983d091d30f9c1f983f11cb63e4c7e788cf805e170477648c1844221c42b185650ac2381423e84ed0d56381a43acb710d462dba110c8710442158c2b084e109ce37dc439c6ab1c25215e04b84228fb31d6c0db81c10ea64cf222ac76f08aa137a377c3150d630ca49a38d6a8443138443882210a0e1ac425e86d7886a3a22358c041044210d470f8e91044210d42838e890776189c11086d70a1a21c424e8873118219fc7598561150e1f642e0855f268a18ec6fd872b0e8211e43588c030ef22d8c77686e327b6196403e8087005e390236bc8711d66010431382210a1a141c1dd85670abe1584210801f086a3a4470f8e890fb212f49a2863b0a9a374a110c4e104410f1e0088021024109f60068ec28443141c110827d044221c475980410a0e1bbc287862707760f1a287d42907fa3f3c2608ec4878f0f6427380411d6621c42b385630aca119c7c98f891ef6102433f8e4b009a0f4442e88590f7a1ec425180f31e9208643ec84df03ae118cb5e8e7b04823a8a13ec6270776010475985670ac2119c2108a711bc6003423c83c716ae3e4c20483f10fb25b8426f42218dde) (ReplayFast.packedGroup 6 0x17949db867c8d6716642d286be8d6323141108bce8c3b1c6c74045fb854e0ce49b445a9848a091c80d425d84ba47322c7c5090959163658e8b288abf209c794450f86b60c4227fc15503da545a22dc45b287646c222dc42b086a4682226c76f188a0c42054c0a907a51036313842287eb07b46a543efa666077a116c22d2136427c213909c845b08b493d842b24f108b621a822c871336546c442af8b8a16fc94042838b7a2cba13fc5c70c76168c2cd8618844b169c2cf861881d316a42d08618819b16bc2d0863a814316b42cf863a80a30e643cf864f0ef1013e36a830e800b3cc40228f2309fe0014724804b049a39e4717845b1dc100167988005008a39e47708efb00660fd2002cf3109fe3c8c022821d1c560e247c8824f000a39e477082751df600cc75b8315044a1fd43fd87f900a6014402788070f82206c7bc827f019a0abc15980a10cc6079c0ba8b54819b033c1f78f84800b39e479880451f22093c27f8f23019a3dfc0748809100e20043fa8ee1000a223a066cefb1e6201147c8824f0bae38ac1ca81db0712072c1cb83990726103479184ff193e32746508ee11e0200cc447845b0fea1fec3fb805300a2013c40387c10f5a3de4141861d019a030c07280a108ce11340f3817510de328a066cca118c22bdc6948637019a17ec65683230f125ff21fac22500a60fd47bc42259e46011427f8243044913fe02282891e45084e0f681f115ad023e0478efe811b084c04687a687f357ac02d408f9d1e0fe472c84ff1f1e023caec82e31fb5023e200808e89ff3a3c21795f91f750fe67478f3f04b2032427f8fa92ad22ff4afc8fbb085e3e3c21583f91f8913fe12c84ff006615b42b794051e3a3c9c144845a89ff15b42b7804b009a3f5a271c4751d3d112e3c1832f0896234a26dc7812a19128e251911d097a4462251c4c9097e49c2250c5cd1e19116e046822588b616342c582250505116e10d845b0fea163c403828288fb16fc130805b29d63d4a22dce47043511565d8810f186d088618e82b90d961c4cbf18825105e294a0e0c2b92b5a045c2508832837b35049b687e8836f14bc46d410d838e4dfa075cfe71fde0b647f2406da7e219f2000c567000208842b180eb0aca13846ec400180da03ac0008467021a520c35d410d8382119c0758221000204343ca871d0b12071428e868b09c22f2a086c0eb0442000434d87590ace06f40db87530aca0432036c0eb0442138c03641c181d60884000869b0eb2159c0de81b70ea615942a7854d021b13842778ddf18de373c4398bf881d708842b385610aca376c27385650ac2159c1108ddb01d631c442c80010eb606dc0e087531bca374c086869b0d1a13a45fd84552d9d062e0c5884e821b15942b085671bb6139c35e40eb8ace158411085631bc203ac2a88de70a4621642b28ddb00021a6c3ad87590ea6139c2748de5021a2fec39688dd11961bac22ac31506524d1c6ac40eb800208842b385630ac2378427f818310b229cc538846708aa168c3a3977b0d724fc40754455832e1dc428f4419aa6a1cc21d2c7990f261ada110c00104421bf420c83a50f2655721d2c00104421bf41d2873f0d750f461e884f4874b0e94110800108ce54e42e5873d1e190e96110845b0f460e9422a84e10ddd116e233822108aa0e942b185610aca381418a87630ec20f642748041182a209c35843a588aa1b8c20c82210ec6000434d875b0ac606dc0e087530aca1584233845b1c0a0f642748463182a02d4375956116e6136c46880d30d6e211c1d287971b75116e22a82210f2a143a22ac22108aa158c2b285611c0a1e6c703445589c2088400085630ac21bf4709441984421d8c3b080010d36119c346868b083211543cd87a307a21d843ad8563036e1d4c2b28db31c0e3b642b285631b660c5435983232956358a22ac5610832158c23382210ec21d8c000868b0aca0f44702441988aa0884233875f0ec6000434584192b62257428e81c503a2118c0db87530aca158439e83d928f637bc7068c851b162dac2a3956688ab0884000879b0f2a1aea20cc22100021cfc37e86ba87c3027c73843d187b2010602084628443000423384a304421a2c1e883d90cfd0f4623e845b0ac615846fb841b0002088434585b30b621ad4251847d08b6158423383d10c9a116422a8dfb038e050423c8b6300f603821e8c68d0abe15843438397008a389c6ae82eb1d2e38a2110c4a308fa116c2b084670dea08845438859083e0f4420c85b70db621d41f04221877a0eec1dc82208deb11f422d85630ac237da35ac56308fa158435a845b1bed1ad625184670d6a1c7c26b87228d6b128c35a81d108b221d43b484d90a391ad625184670d6a1dac1ec84628d6b157c00084a30d6a119c1f0847d08b6158454387708d6b1a2c28e81cf03a6115434344a388fa116c251447d89c211f4291845b00021a6c3ad87590ac61d4c2b28ded0a9a37d437a8df108f21cb45af88dd09de13b44658c011be61bac19d833d1b4e1ad466e46f589c2116c2b284670dea2d7c71e83f127011bd623380010c9a159422d84e10ac637b47268c7908fa15342af809f0dea387c34346f58b9613b435b447d89c2116c23e846718b2116c37a856516bd1bd62338589038a551c22d81cb039200042af856508f22a046f8864d1b96172c343948d2659)))) (q (q (ReplayFast.packedGroup 6 0x5d42ec87df110e1ecc73e812b14a20774290876909be29340988e6a88771c4c2918e4f148a11b405388f91cca2944524840f1cfa2234443886310d6235c22384490ea210ea2ecc09f28bd0ac61588523123a393c522846d03e6176453287810af2225c46183bd07763a34350ca510dae570c51345f987720ef436586c914163ca452645d98c6e319a21dc5d90c8619741d683bb077a10ec39683c1097a1a8c35087f325ae22ac33c85f925c13a36158857118ce13dc744c6370aa93a0e1be89889cff0de44c442b19c9e29146338e7f1c9e291432e8287076e0eec33c94f51d062944293840f217a4b9415891b29d07551c0e894469cff247423683bb2b522944720962f131139ee7208a509cf3045c356967e98cf297448e8e4f148a18fc2398c6714b2124c3c58e790142393c52283bd1c660dec5288a270a4e06d273cc78b123a07cc31f8473014e0edc1dc89890a82027c99280672b662e32633c91d148a297423983bb077a028434f8c67131239e4528871d0a9a146273cc91d013e0eec20785350afa42f2633ce650aa61384633469f923a0eeca41849d1312294404f869e9cdf07ac735c4ef12a939962a78e409cb713b45304e4f8cb2393a72cca270e221b5c5284e4f87720eec05f84649c97392c153829b1221392e48682a1135d392624786110815391e326845c9c83060caa34e378a8a14b45554e31ab5229a2717c48b29b938ae1dc83bd025e04c47134e29817e4cba713ca111e522a0a710c3430daa0c3c0e393829c3f1c44737877d0d46384e44396c096eb122c5ba4e0f88ea0d92706c2010f420d049bf4e0b83ee5a6219cc33d06722fd2704d1ab25060b7489d4e07840a4e0a702c58d190137d63c38ac89be71a3c2594df1994e0a846654def86824fba6f6c1e90a564fda63dc5270a8214e463d4de5816a12240724de38a8607a4a444bf999ee330461a82b903c6152cbab4beb97d651cc5fc4de18a121ca26efcc6f183210bc58dcddf04862c6a6efd07f04b641826cac53f0a72339a474cd9511d137764e789ad054626e26e5c1ef1b95376e196831b1961376658382a5194d373e31186250ef1372e05686472ced37269528ade9b7726e448582a113592e865d082a5158d36ce2cc8ec89b3f17147a84bf78c9e2fda6c5c6ad2e1d354e6a982ab05522b3a345c5cb0d161afa6c4cf4d160d35ae3b0937e9acb0aa45a143a58b961a2c1d24b9bac52045c5cd4d599ab22ec230dc25b0c35358e66b847119e534963668131269e52c25e9cbd3063634926accad9054e2fc26a9cac7174e0ab45d84d29840e0392692c31717e12e066928b8105560aa45a64b8197020a9c6e44d1f96ca338c1538dac9a3b0aac1568cc89a2732ac1528b0a97a72f4c1968d5299ff38d4a758eb699d700f46454cdd82c63dca651c6d50625322e0b1812497bf2f7c68c829f1b59321e3cc806c9903320414e829b1685320668c82a7162931e6089855898df31bc8b2824f235131be12d824323dd306660c825b048647da60cd1b5049e459a608c46d1b3d2c6e127907091ab23546088b1a9827296c155891a98230a7414d8b4a96372c6c1538d1e981f11b466a4c0d816a02bc21045c18b8216f494e4c0ba52210d48514c01a0ce10d48cc4bf997d6458c127919c97ef1e4c33e4beb84b634725eec64f00f92f2e57e832315f12dc617b8bea96df1d843b7867c96d71d14bbd4b5f8f42507a5aac131269e56ea597c64d2edd2ca60f4852b0af12bde24787990c22507a540c47927c5294e09b938a92bf1b7cb1a495da4420b5c88748e9871246aa392c72506e1233e15c95532b3e550243ad6190f7d21ce11e93b700ba4cc21a4c6d5069121c60978ed3190121be0f2809f1dbd216619082a3171d213e3f193469067166c2d586be904f0984ab448098b8e19e431d456d8ada53c2403c12317c120063bf939a8f83151cb6c47a78b3a18ea282c2ad08e62d1a0dac40f0e2e05e473e8505111a06d443584488f37050c36f9347062608a41ad4771809a09342ed806f2c0a556a3adc38f025e1faa055c0ab183211ac5fd40ab88d202aa3acc78302ee14dc738474f814e344a39ec527081e14162bc950f0a090bde39e8c0505ee2b4c23b837f17260e041b98c0b2abe2f7239ec71b09da302238fc4711c7d1c6e1bf8b9307020dcc6058bdd0d4a05d4389877d06fe2e4c17b8ad303ca1c6c358c09f08310bde1bf8b93040a0bdc604838118161c6c3588d5b1cda301460386a512bd1ac6358838118160bdc604833f179e088438f46b18d620bdc604838118161c6c102837f17261cf460387a11e5e0dcc18a86a506b22f7438993b311ba235c465882f2b5a0adc37685ef091e19f43b7864b283a5e1a39ecbab0d622efc17b8c090bee0a7c3a78c050e7a50ba3a7c6b1177e19041c08c0b0e360dfc5c9847519fd1cf618a8bab05ee30242fb838118161c6cbaf837317ba1c4c9d9970711b91ac617b8c090702302c38d82050166512499883730d4a301c3b18bdd26fe1c4c358831527662eac46e85f72e0d0da616d918885ef1cf4ad28bab0f3a08141bf8b930e360dcc9c1937f17ba2f3c18a81750e260ae41b48833105e20a446b8753180e51245df821f05ee1d3c39947538efe570a39fc7a11e5d1cf61c08c0a8e3f0dcc5ee471b86fe152c5c946f580961bbe2de8f448d6b) (q (ReplayFast.packedGroup 6 0x7323e6c0a708e618fc15585f70f99187e30f837f0fbd1fae183823c8fbf16c4011894113021ac61b982cd1055187e0ee81470c3e1fac35893d1106e20e41a187de9073004c0a380230706047c4bc806b06623fd480282e30e9240d241bc383134d1fae30f81dd03d6148c1dc83bd0fbe3ca44628383132625e419a813100d6055c3ea88990aee267c65489a302b2263a3efc38313011ac64628981144207ecaca461f86e6187c1bf89848c3f16c40118373059a187c71086b106fe269a358c61f07720ef479486b106fe26aa358c3350a461c4c3be86a527662374465837f2b02264a30fc37f1301106615881cd03ba148c72785b10046004c1dc83bd0322079470683730832051c30f82cd023e1ac43f58a0f140e159c053810f071a05d438981990fbe1f9c3d988e1025604c49d98a1314421b4c26f47eb8b62008c166814703ca393c2cf83b9077a3ca44628e2127a21ae43f5806b27ca26f44db89c5066a159c053838d02ea043cb6f47eb802606440a38023023e16c416681b08d63051c2d8859f1446231471093d113b21ae46dc461f8832077409781e50a46043c18d949d013e067220cc37303ba393c20c80a714fe28ac4ac83b10d62088453d441986e60774291861f0d62253446293d112a205d44ba871303ca06442d880230b3e004c166811f1c4225b435c877d0d4a06c420c80c912ba4622358c1e50a4616c401183b1059a1fac4158a211446281c3be86a50e261ac2415c201068204dc6b5830e8fd7008c1dd83bd02e205dc0ba8a31140e148438fc341026e556230fce4f0e3e0dcc00d85a707760ef4174861f02e205dc0ba8a3112a214843af876b296e08f4149471f8ac215942b38a7312b21394535461f86e6079472787eb1142234430f83b1105604cc70b8ea307623a641108ab30e3e29ea415c8d1071e070c41588371072385e5208a3d063a5f4241cce1715860c7488d461f871e07944ba89510c3e16c42cf85ad0b4e0ee41de812b0266164c26f86d3044225b23f5c38f05d20dcc0f28e4f0b62006c2cf85ad0b4e0ee41de87eb025604cc41c823d1d463a542c984df1d4f1dbc1494e95876213a474a4ea392ea13a454f4e99876204cc2728e95945e088454e483990723a8c74c8e951c2e254274ac3b9077a5344a5b8e95152d3a8e1dc83bd12ea2a7c74a94b69d333a644ac895108e2557a74cc3b9077a572ca5b87f30ec2137caaf8a2e9d2b1d8426f4e9192c21b5c4a84e0d87020ac2486ca191e522a5a221c40f14d107760ee8931285e0c54654893506fe0dcc1c08909123224f40ba84430efe249473c86ad03c607044828341122907761bf890903ba24341b9955f123124367278ae691e705d4ab245b5922a3ca449444438e2607761c0893c839b0ac40ee837f0b6a24e40e684431c1a2414462890d067a0ee41de8f2912524f446548931076e3c844844443922a23cc2da89390d96073465489310f0e393c49085670b62008c1dc83bb0706111c484892d0a563d941bb891905725674931844324cd23ce49e85b512720dcc4794e8fa38a0b5c93948f3922a088448c45b5839a23cc747834d0b6a4d82747c1cd079a39b2479d383079b0724a2341cd9c9e248449a83cd09da24c423788f3122a13cc49289051d1a43ac44b8855270607140fd9547121224b408881cc91e724d41e688f31d1e0ec44824e8f921a13b4498812f064a0ec43c5837f120a2424a0d892491e70f3449a8e4f124256541d896b303c207140fd89051262551c484878b08de24b40bb852b27ee044449243cd9c9e248449a83cd11e608921e6c939126a393c49083cd0bee2434479c8c51d2224c44798e8e9d2324e43c28567122a0e3c31f86cb1d22228c44a846f11e615ca748c3bb077a1c3c28c892d0e2e1c4448c837712793a3e49289390b62008c2cf83b700260ef427786bd024a57f2479c925127216c4011859f076e004c1dd8e8d126213bc48286bd024a0454355913b085a45221e6ce4f124223cc4928e911262138449483cd0a8a14b449e844712590f3674783cb079a0eb41db83bb077a4b9497b92bf0822104c24c849b2e7d3a4649285b10b3e0edc1de8e8d25ee4afc25e86bd25f93a3e1db83b9077a4b4c95184b725a13a3629e85251212390449641dd85620dfc0ee4e7f9cfe2acc3c58aba9cff1e143c38aae9cdf088450c4e6b844225326dec3bb14fe2aacad48ab698cf07cc2ee41dd83ba0ac2505c5b10b3e1afa431ca0712a228f4b758a408fe711c423d8a768ea3260479489928bb336f486841dd87020772223c3bb077a3f720eece4f01420dcc3278ca90d3e0774a2389ab03a2551c22341dd83ca393c34f81dd148228d476885d9146205c4aa3469f88ee11b453941dd9c9e0774539955f14fd07760ba809f0776176455b854b217a103c55181dd2a8d176604f81e52991112631f85dc888f267c4cb81f31da110ee868904901924952158c2b10c9e319a158ce4f148a319c1588a590876289c1de83bb0dae2944207891d08da111c24590b8888f027c73f443b8562296448e8e4f148a11b4633843b088e299221dc43b0562296448e8e4f148a319c1dd8e2f1312027c2a590bd081e0774aa38a5088770ac452c891d1c9e2914633844914ca39bc21d4449923a11b4223c48b0d3d10ee291838d1c9e2914053856707720eec1de843b1312) (ReplayFast.packedGroup 6 0x29762b28563152529664ac813114d5234605380a511a129461dd83bd1d2129361dc83bd141e3ca453545b587720ef42da4a4986d62562522c78707720ef4375814b0d431b2c3504a2787720ef44ee8f2913e128861dc83bd0d921b2c3a849e595263ca450a49d582b225224c4c3830501141631f850492ab1e3c3c18ab692a302d4232491d8f1a0a8c33748f98c7e1904468ca731c9e27e2466c2ad054a0564140894907622802462c2250c752236ab2950b2af1222604f893c90df028c22f486b88f221ba433c47711dd218e207938c907305644ee482b84b2090c808480d83ce05dc0cc47f18e221e0c39841d583aa1de23efc6d506191f6623b81f329c51d361bf82808e37393c98347158b8a086a113c5db044d17e60f9878f08ee15ec44d87c90bf11a865118f29153d17e623b83b70772185420580670112212431b8a0512ea193c6828f7d1585094e5f5825289f30e3c1c889dc879b149ca7e4281879a0a041b5c3b907760daa140c4f914b20a0453283bb077a5cc42fc8a510dae38cc2238a271312148c52481e90aea225c42a87c08bf313e4b988a4514b20a04532815913ca149c2078e8129fa219c4328a271112225474188cd0e9a2ca227cc3cd05022994011801307720eec1de82b114a2123427784e114925daca418955024229345228bc713110f3648e828114ca17e452c84f9079a154c35043cd82b20f3498383b7077653d227cc28114ca17e452c82b114a205641e6930707760ef438a908b09f2423a38ac5f914b21c540ac83cd260e424238ac28114ca0ac45288159079a4c1c52e89e5123a02942918553131211e40f2817729291a8604f89888bf324742fc81f302b227941e68a5d0c824c1c2ee448587760ef43ec43cd850218dc53242818d420a041e686ad14910a062428a590502262429185291cf51a862428a5907720eec23385f9123a5dacb9845f988ce11ec2388a5d0c3e29121e6c48514b21e041e6954d0bf1106632683bb0772106230fc3b90776391a2fcc4852d1a2962242c72b01420a044c48a491cca294439585b10b3e0eec1de8225148a103c27084ed149a298435b84970d464b8a222c72b01410f361dd83bd0e263962140c3cd1cb60f3439580a1044a29141408a49077a0eec36b8a2702b2279432385670a9617e4b6243cd8e5602841dc83bb079a193420cc48108b90f3652c81e90f02152c0ac89e507760ef452297310af2225444b886511863a04350436b89065daa140ca510a960644395815913ca103c9c6888d10d63a04236846b123a29742ad95bc844b0ee41dd864d090a11720e6c4872ed5056672781cd044a0a040ac8a45131229942b3836b14ba18fc3bf83cd144e1c4c2a5875308d6235c6f195d314b217e472d43cd85020734112815914ca0dac52e8e4f148a26241dd83bd0dae527c528436ba89207320acc2050036169c0ac95952706187a0acc0130046106408f85b106e60b3472783b902b229ec4d38a3d12da0e340ba81e3021e0f3451082b9063604bc1b59114879b393c53d85b10b3e1ae41dc83bd1e52231454e83cd02621ddc1b5c5670b62167c35c83bb1b7e4524222953082b316c42cf86b90026008c20c811f06e60edc1dc83bd1b7e0dac4c789410e2a494408a83351e52231427a8979195243b412c815913450dae6df85b10b3e1ae41b983b9077a0dac5208a2d12a21df408b833503c63aa44318f29145d0dae2d8802306e60b341b5871b1cd625d238dc17503c6043c88e82b91422288c389877d1cf10dae0ba838d0b62008c1b982cd1c9e0a1c1dc83bb077a3ca43bb836b066a078c08791491d961c6c53f8a9f088a5b7a38dc10f03c60cd40ba87130efa39e47548a8286d70edc47483b90eee16c42cf85ad075a169c1dd83bd12ea256438d85930a92045c2518b1707960dac8ab91490d0a171459a4715930a1a0e4d58221130110662d8802306e60b3400d85a71056106430fc23d1e1d10660598082879b0cc419a89d485030e041408a510e96111a140c74b044a26240bb83cd14b214ac0f48e4f148a23e40e68287075a0edc1dc83bb077a5cc420795a925564b7c963848f14ba18fc3c58b8d036a1cf42de85d50d061c543f89211101a0a02203c08708150f367278a450562294420782251312008c00983bb077a292427784e112aa0484526811117790ac62a68446844b07340eec0b31df210149d841cd8562073420c861f06fe07741e689a31c9e263423985b105d2008c165801b0b4e1f7c11e897905560c641128253239a48948bc84070b5108964d18979055623441d889a7044a20e42fb8a570e9235ae0b1919291a325e400980230b4e25049e8811f00d6295c9be81b0907326ac4bc89a30b62167c4d382250d7217dc35292568fbf07741e689a30fbe0c541a6834b134e2504365878503d604bcb56898e8fbf07741e689a31c9e26342398523285e267c3c587df285e267c41c9595134e0c74b434839a85e267c1008941025e0c6cb6b898e879b0ba40ee8e4f195220e41bf898d133e25e423895cb12825ae44d383cd2b2920e61bf801b0b4e090411e9337039239b40098ca90b62008c16581dd1c9e26344cf8471107225049e88359023e01ac52b8701036120e6654899f039239b418a85230762269cb4387df870226aa039c1eb00d601ca3e6c7850f99187e20c82b10c3e))) (q (ReplayFast.packedGroup 6 0x3161f080830f2a0ee41dd94830e96162462c81c90406117c062898f131a2424296840f08da4b62062d53b0a6a03144928a69013e11b486240c5850214d40a685b10b3e16b42d380c50b6a164c6f189588b6b1e2419d96f4818b0a040f3814d0f1205e41dc83bd1e52139406283a1108a1f9c41d81991cfa04444ac4365829a0ee41de8364888b0ee41dd863d0c7e11744c6443da15239ac86144078c7e5afa1f0c637154e020c20394830f2a05343c28997150a151c3a581752a763164140892d055a0f82203c63701062e345538a85029a13bc270848d12c22a4c49681eb06760ab46a540838c6e020a1e6c4972c550d9636486cb1c4d06d61db83b9080d020e0418139829a0ee41de8139087a393c0da8a8d155e2a9c4fe893510fe15840bc80a508ee07cc54d97d51e52228450e875b09d225a20dac139087a393c73f838d029a06d42b1871706ca24344fc88f912621d7415284790f690d960bc87170ac6393c73f838d029a0ee41dd852708ea15cc450889d06ca229c31e864108ca27b448880a310fe07cc51389f10eb613a44a443658d921b2c51391fd0b6906d65428aa313ea24b429c8475054a19041b241399cfe04e40ac83cd0c7e11ac0da8a85154627d44968539054a0d960f98364827339fc22281b5150a2a8c553892d0a7211a40fa82ad06c9020e73f836b087a04e441b8159016611140da8a8515462a9c4cb90f3280625841548083139120de73f83cd0c7e06d45428aa313ea265c1c082810546500a1e6caaf154e27f423483cc82730dac21e8139106e18fc32389fc906f39fc0da8a8515462a9c4fa853907060a0415193e08e7b0ee41de86c90d96279209cc0b302b20dac21e8e7f029a11140da8a85154614e423485731142211c09c8d3f12c2021477c4139954e05641548139139106d639e852708d206d239ec38d029a2434bf78a88888b1d5c31f8aaf154e07d423481790e7910f673f838d029a29a45398a7714de158443f84750a4a1c5c52685730d96226444e88a7119619044f481590646575c32f838a829b0eec5478445156614e40a6843d106e2aec23a90eb112a225c44388c310c628f43a9886090c720dc050837d087921865618c6d155239f41b58a7a906f10f40a6844515662a3c29c83b907760ef471e8a7b08d220dc55486d71c6628f456187812e6a5a3241bc44515660ee40a68e3d14f611a421e81f9151e14e427b88370aaa0e0c14091ed112a21947408a010166123c5fb840901cd20de1dc814d1c7a29ec2228ab30776123cad4443d887a111455989a7029a2a3c29c83bb077a0e0414091ed112e215441b85570dae121451e81cf21e64ffc7a6896d02120c549f94837888a2acc5478539087a269c1c0828123da225c42a81e9088e4dec554443d888a2acc4d381e9029a2a3c29c83b915861574af780a1112a38f44438a7b10c62aa4aa381c503a2123c072414d888a2acc54785390b62167c1db83bd127210f435b814d134e157404f90ad219612f4868414d8e9a24e42228ab308ee2a3c29c81f30aea226c0a68a01087a2b0c3c087c9112e230c1db83bb077a0a8473b95c3147a1b5c2aa94e8887b05345008939088a2acc23b8a8f0a7207cc2ba889b117210f4140878f150218dc55d443d927220dc49c814d140211145598477151e14e40f9857511361f2473b8b8c829b24e42228ab308ee2a3c29c81f30aea225c461886110aa0eec1de8e4f02b229ec3c78e0d087a103c55486d7147a0534ae189a718da2b0a706c939013e269c1c28939013e269c0ac844515661e3c23b8a8f0a7207cc2ba889711862b0cae1837914792dd61dd83bd0a423ddc28c4a9d876e0ef495884c925dd22ce8a884bd22651fb61db83b9228212f4897467187720eec1de91452296110489f4445888a089453d8a8f07760ef445984910fda138454e86711cca2aa4207849725ae10d485d4671888a2a3c2708a9d09de25b41128a7b0046004c1dd83bd134e0484088867105622f045544671888a13bc4b689a703c622ccade83bb077a2b0c2ad86d7147a05d433847ed888a22cc248822514f62a3c2d8859f076e0ee41dd8b7515520ac435b8ac30d5a4ee2338c445044a29eca248a01015a0e442b38a8f09de13844b68a9d0fda19c25bac445044a29ec54783b707760ef42078e59255122ce222848b088a089453d893908da0eec1de8b7511664b5c21790c296eb11141128a7b127211b41db83bb254e103c5548e65134e027c85448b3888a2a3c2d880230b3e004c25e84bf09de138454e849715520ac45ba86b702424542222ca8f0b620edc1de8abb1c1a385c2228ac32906269c72d893908f2027c86190a9116639ae25e90c89cb7111456182b11552383455d8a8f07720eec1de976b14f611ac20792d71cb3125c2708a9c9c2f383455d8a8f01421e54158948318b22aa44d389390a5a027c23c90c49c1b2a3c23f8a7b0afa138454e8de31552111c0504de387760ef4ae34837813e20da6dcc1ef1ed90d9e0fa832f06cd25461dc83bb12a116563c3859497d7029c052898d1c9e25f25e3c7971e5d29265248904977b07e45dc4b8d87020a0259ad40724b92ca61bf811e8d430ee41de86c90d412c5e86b90f705b243fa358c5b100461ac2532c3bb077a228cae9871113c21b5c4fa4a619e0e1014712490d87720ef436486cb1219) (q (ReplayFast.packedGroup 6 0xf0c2ed8621042105e62a286a30efa1c4c36486cb0e7a05e420a41b78a8a1a8c3be839b2d2e237446596b506461db450a84e5036e284a1e7c0c50a8a053435185b10b3e015c35b8023076e004c1de83cf088a3904268c12727a9111626883cf07720ef479480c50a8a05343be871301060e342ca8e651326159428888a30c7a0ee41dd857d0afe1174222898d1346191c4be94490cfa13bc48485ef0c2a250470889788b2b0f3c1dc83bd1e5203142a2814d0d461df402b802316ea13d409b871f050204e4b4b8a9711ba232cac083152ab113461e783b9077a3ca4062814d0106008c1dd8a211cca3d9c486813905021c7c27a43cf87720ef479482e9018a15140a686a30efa1c4c2d8859f00ae1adc26886c90d8a1b1c39e88fb02f20f3c2aa8415882a384ca3e44158b3e16b420788c514990f3e1d683b707720eec97392c125aa103c20a83c10fde0f3a268c0c50a8a053435185b10b3e015c35b83b7077613442bbd2e7258210bc6c244d187720ef479480c5029a015c2aa80a114ba15143be8713071a08942688a6f15261444451864713ea0564a2497e912591446351877d2d8513462a286a30efa06dc5358e7d110e235cb4b41b78a8a1c4c70981b682731c4c0fa84d0818b015c1dc83bd02723ca454f80831356053454884b5018a2aac43f88db092e2adc44588812b421442062c0571522020c4d584b507720ef409c8f29153e15941cb80c5029a1a841c683bb0ad639947b381830d3e2adc3b48a7f0f0e11a42b98899112a228446588a3108e191c50281590aee25d40fb81371e32077c4ec80b30bf624f22bbc1f50f0e0cecb4e44b58a46390471b41398106015c4d58a9102722adc7328e3700ae020c4d58139156e3994555814d071a2a440628a23096a29fc3508e7d111622042bb4407871a1e1420344b58ac61a841dc83bb077a393c1128a05157e16543c288a711060f3454f847f0cfd04e602b8083135603140a686a115220e341dc83bb0ac215c43c385971556149443f8a9f096a2254451863d0c8629fc4a8845d090204e2321c52510fe2a7cb9b84b48b2f05343c3856100ae288c04189ab018a1a845488901071a0eb41dd83bd1ece390434f875f0ed6148c53f84690ae6226444a88a11196228c42386470c7e190c3228a05157e056419195d7148a17bc353869d0cfa165c24787ad127a17ec2fe469f80ae020c4d58e41029a399455b87870ac2148c1dd83bd1ece1dac06286a1071a0ee4727845d140a119c2b98895114612043208abe8b2b191c3208a7f044a2afa2bbc3cd033512d62bb81ef09d225d2062c3bb077a1c3c38b8f671555020e041871300ae0644062855b0a0616c42cf86b7029a12d4542859508871a7c1dd80a1217a0894221469f813e0284ade89248b2b020c0a6877d151207a4a8d44b58efa0edc1dd83bd0d464b9c97c92c10e6210bc25f8db711c1020e02b8191018a156c281838d029a1a845558717096a2adc3c385951e56225431e88871cfa29fc4a88082896b2a4455581910046004c1de84ef024225d408884b50337138454f40c583361c4c06281910b62167c02b86b700460edc00983bb077a2a440cd870f0a32049c6df857d022e45448a484272275144627789748a07152c2a38a90833703141dd83bd0a22140c3b485210a32066c2be8e248a230eec1de875f0afe1462281c0c507760ef428195470a421dac0cd857d00ae0284a8f80e2833716c42cf80570d6e05341db83b907760284112819b124a24f449086a30afa42dc9dc842f086a4b720cdc057014208942be809f0a4605d42d8859f00ae1adc0a6819b0fce23842888a910efa570a288c3bb076e0ee41de958714fe11b485b90c3097a42a2281c0c500ae0714281858909160282281c503039e07140e980c50ad605d42d8859f00ae1adc1ae8023076e148c28887790afa0284028869f050239b46df82cd1afe2f742778b348d3f05343c481e70d3e39c4a6c88888d3f2f74725450383a2031402b859f0b5a085431d40c58322015c2ae8b752a8e1da438780830772073c1de84df0b3e16b431d80c509e9020e0ba8057029a020c5448ab71262151c3be86a30de1020e0ba878703d22b24a8d893c80af015c0418a610909031624781d1291d015e04184470a4612140b883bd1c660ac41c6814d018a267c484878703e6509c23b88a117d6015c281894080af15841dc83bd00ae1d6c3a84503933e242423b814d1442263c0098023024e2e7c18a833327ba02244bc43e18d3e2b9c49840c5818a020c00983bd1c6612140b882b1029a16c4011859f0d7a049cb5893f912610316041848502e20ac40a68a891bea2492041c0c507c2020c28187b5091a11fc29a83bd14d2248404f857d1076125c86547b587c2140c29a80c50106103c24681910046004c1dd857d09de42f4090809f0b6a2492281c3e10a0614b441b4503818a119c1f08083106e140c0ac8281070625f4a7e87b4906f0e144c74503818a0f840bc8717010620dc43088470a05218604180c507c2224473e88db107711fc2708a6a8a07154c0a685b10b3e16b42d384ef08fe122c270848d0a06125c62a859312520cec0f687e88a070eec1de850325be222c207888114d656844ac4837818a0f8404184ef0046004c090857d0b6a103c3dac47f131916d61db83bb077a4aac96f84bf228d) (ReplayFast.packedGroup 6 0x5e419181790292020c02b814d0b62167c1dd83bd05621adc11285550aba1b5c5ba8a3514821c3c3c386a3036d0ac6041817900ae05341bd8a35171a1aac1bb83670d960f0a112c3b707760ef495592df097a4b9a0bcc149010616c42cf8365044a1af40bc4225876e0eec1de82250afa4aac25e92de844b0edc1dd83bd254e12f496b417987764b742be92e68293020c02b814d0b62167c1dd83bd02920d9411286d705621adc0bc8a40844b05241b28139044a020c0a685b10b3e0df435b841902f31a8c1db81790afa110c21e44199556103c53f437d80ae04e40a4822506f628c42078a2a86cb020c02b85230a5a151c20a844714620df44cb414981060524191c5230422111c20a414980ae0eec1de81490dae28d419183bd07760d92191c14d00ae0ef41dd81490dae28d43c38573112e230c0418b7514821c3cb4a4149827210640a44179a58210bc868414980ae07340a48a2b14de0c8c0a68787010616c42cf83b7088a1adc53f86a30e2205e4960444580ae28ac041814d0b62008c2cf83b700260ef435e86ab06fa1342191c5010aad05262078149010605341918465099a155c2228554899b05343c3857311361f2449680a703e6015c5188139010616c42cf83b706f2265c04f80d7215a18dc03384bd0d6e10ea232c139010605342d8859f08ca111435b855515561a8c24792f288cb053439e813901060edc1dc8557132e123c042840b256617bc25e86e8888b1cf41bb8988864704e47448322829304e402b8419029225642078a508293053409c8419039a020c0a48445081e4bfc526444587720ef45c58a14839b2a8c2078a7282935ae40a641398106015c0a683b907760ef409c8a390dae2a9c2b1852d088a39fc557814918aa3ca450e838f0d96140c2338573112a22840e684fb09fa103c4518a770c7a254423284e9126a028c4b481f30eb507360a680830272111473f8aaf077a0eec02b8a390dae052462a8aa70a06119c29685731132232c26681cd076e140495545038a5a0edc1dc83bb077a19fc53b8469081e4a9c2b993ed0999052609c8445155e0ef41dd805714721b5c55383b902922a6c281867f14ee11a4af2450382720ef40a48a9b088a2abc73f81cd01060eec02b8a390dae2a9c296814d076e119c2b988991196133495c850186fa1552266c3b9077a3ca450e86cb09d225a409783292d0a1baa0a4c139088a2abc73f81cd01060ef41dd805714721b5c553852d029a1b24280850308ce15cc0a49589113225a418a888110f2134c266812b021210149e24503829a020c09c805714720ef41dd86d7154e14b40e684450a020edc28192b91d364af2281c14d010604e402b8a39039a14042d8859f0d7a12d2280c6a306fa2afa25ac3bb077a4b8c21392ee888b073422294830141111609c844508fe29da222c139077a0eec02b8a390dae2a9c20784b5039a020c09c83bd0776015c51c86d7154e14b496f8553014107360418139077a0eec02b8a390dae2a9c296814d134605dc2228aaf039a29dc20784e118aa2a6c280888b110213bcad08968839b04e42228aaf077a0eec02b8a390dae020c28183bb07720732281c9a3076e0eec1de8935013e140c2888c55215642ec213857d218514461dc83bb077a15f433f4503954e14b419184b589c23152222c139077a0eec02b8a390dae2a9c4d18177010614b40a683b70ae21e1c9f58557112a219422289fd2dce29dc1b589350646027c85684bf10cd1116b4f8158888710bc95b443d876e0ef421e44158a06151425a89aa879f4a2c8504323876e0eec1de92df257210bc86541398106015c09c844501420c8c2238a310a5a1d1c22143238a46111409c808300ae05341db83bd0e921d5428884150706154c1e78281146a0f0c19187aa882b008c00984148a2304240a6878500ae008c00983bd056238cc2428a35130a04840b881c503a211d4477809f1232059406f444586f60282221c3b7077a495492784bd246910562ab84ef02410f3e0a686c901060edc1dd83bd0706154c14083cf092e48cc920842f211d0f3e551847506ed04e6050814d0272015c36486cb06f60f0e1dc83bd145e3ca450343658dae38cc242817100ae261404193f9029904e602b80a102720d9423a814d01060e041408377865e2e7a1b2c37b1469084629c852d154504e6050837b171a015c15682a9054624644db94a313c103ce95f90af08624ab2041c057145a020c1bd8a90818b0ddc140408380ae28b404180c500ae28b439583bd07761b5c54285330322156c22140c580ae28b439583bd07761b5c2aa85b10b3e1cac35b83bd0776015c51686d7150a14cc6df813881070de44c74057818a03cc041898f04223994542853306ca05343be871300ae36fc396822111ba284446586eb065e0cd414086b112b5084602b8083018a05343be80f31b7e0842167d5c3286a47b2108ca890a7e263c38981b78e5a23841bf889d23da0a020bcc53f084e35d209cc3b7077615da079c0c50b62167c02b86b706ba0534011801b075a0edc2d383b907760ef43518545079e0b3c0bc813902b208fc0db80f2827304e4486877d02725a5c2e78a18836f05e402b855d079e03140a6837f050204e47374179829a015c04180c5079e1a0c7328179036e1d32079d2e725f24b0496a9273242e47fc34280f30782)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c4366958303de27043e887d510fa1ecc44c83cd02e257bc4e4848513b1054602b84f302a10c8e09c841882f71e641a78f2e82a3019c015813900ae0524276838d082a0dac0a88a7712d22a34557817b03de11a41914415805610f420a896900d624d220ac06700ae13b40a483b70772184420584670902105221ec94d00d6245220ac139082a056421e806b125224c4492891103de14e410f85752b1e569a21ec959120a256c4b2894903e614e414e8d7128ce15d220ac139082a24144ad8965054e14e41c54415827201ac4948931124a1e3c29c8e010f550e3602b84ed005604e41db83b9128a27444d989c1139a184409781ef0816119c191c5392cad00ae01580570646019c385870306860a041a38377076e0ee4276840b08ce10f40a88415071a256a20ac013004604941db83bd0eaa10544a282a712091056033813903da3cec20a443d8056015c19180670e160ee41db840b08ce13b41a1828106ee0ef4794813912d22a6c5578a8d026204543c78db88647015c015870300ae00ac1a3801306ee10f49e884ed06d60d0c14083b9077a3ca409c85b100460eec3858405024a0c8c25a82cd0dae1334232895b151a38ac54481ed15ee1e3cac189ed0faa0a6ca8a44cd8026008c0928945138a26f44e089c9022a125c33844b5887a004c1bb802300ae00ac1a38125080a4f44276836b096a26f44e684692c3512d61bb8057005610f400986d506460c4c0958023024a1c2c2768343050204e42328a890f1e463c4ad4465876e0ef4222c75521e231bc1278ae08647004c1bb802300ae00ac1a38125080a1c2c9e8836b07720eec17f940715ee25a44e8832314ee2a348c987772c36045412d844121c510f602b802b068e0ddc381870b087a295c17f8023002604940d8443d80460edc00983bd024a2c644e044198f1e1b9220ac3b7077a2734544893100d62c621c6c9c100d62492191c05700560d0c140837707720ef47948969153604c40ecc13900ae13b45468aaf022a56d49b4402b87720ef4794802b15360ddc4b48131064627441c6813900ae13b45468aaf0f1e3534a0d893513460dac53b81d91df2019c23494cc83b3015c0eb80b3280e05e2015c32306ee015c36a83970b62167c3cc841503b205e410e94070c9e1844386802b087a1de20ecc1d900ae1e6436a83970b62167c20c87790c221c3421ec7370d7d10669e883b9076e015c30886750815105602b832315ee123ca0396dd02f1066e0cd805687c3187c0f881390f1e17e415887ab0a7629a21e1c1391ea90c8e1c6837707720ef4794813900ae0c8c4b48a9b03da04c41f081b7155e1e3c30b83c303690f861bb832312d20ee41de8f29153604c41c681ed0736015c09c893507c2019c0ab84ed0faa2abc420878f299a4da438d87f287c30ddc191896907720ef47948a9b02620e340f6813900ae0edc0db8aaf0f1e185c20583c388ce3da4546432380ae1b5402b83230b62167c31b86be871b0a0412ec37304b90df6320861d0cd905364a2829b129104e609c8057029a0df4ad28281010e185c1bb815112d20e3415189492d4a0c5c4a6438d86fa0ddc09c814d00ae185c0da95a5050213b44b281f508ce0be21bec14d00ae13cc1be831500ae185c13d437d827206dc4b2890503e6015c033840512b609a44b4861f12b20f8429c80a70aea1f6444d809f0f92250406d837f0c1e5e62134c1f300ae1b8c1dc83bb0f163504466847b11360ac43e4895910de036a0a6c05709da053409c8057076e0ee41be861109e625144b2890527a2256c0f9840b08ce12044ac85390aea226c3e48269054e0a744ea4269814e0edc1dd80db04d232321bec05709e604e402b86e3128a259448289691a8211ec0f988cd0f16226c9ba88b91292393c4ac82b10c7e54b20a6c14d02720ddc195894486ef13cc02b414d862a053414043238f32184c386415180ae0edc1dc8e48827304e418a80571a920c8a0a4c4e700ad04e618a80570036169c0a88149065a056411f813906cb185c13c414982920974191c32d0501097602b85b100460b34710415180ae05240a3831527a21024202832302a21b5412e836505021e741c08a0b0e190d9602b84ed073607b498297fb0f32187c682870d0ed618dc34d8b750aaa36f429f84da82a3019c02b84ed09ce0c6c5098a19122a28442b2813103de0524503838d065a04540ac828102a227741bf87d1014a5b944c04323828e015c0a483150b62008c1db8013077a0cb4140879d26fe0e040e382cd024a282c027875506362842158c0a708e250ccb82425d80ae16c40118229059a1f7a112c5a904b905261968148836f13b402b419b8c26123c0da41798daa0c420a6cd4900ad05261b9828082730c6c19889b2810712f4967405780ae05342d880230b3e0edc00983b907760ef404181390292119c30f81790d6e06dc0cd86d71cca290451586a32772109c25a84ef097e04848a4419b810605242d8859f02f21adc0db814d077608940cd843521820eec1de84bd2175066e1db83bb077a4aa495786a31556125c0cd422582f2020c09c81490b62167c35b84670c3e05341db84270856106435190b0836f020c0bc84150b62167c35b81390292119c30f8057029a0edc1dd83bd036e1b5c2aa8dbd044a1a8c21392c0836f28d42348a2a82f318dc09c41498106) (ReplayFast.packedGroup 6 0x4547ca4073829201cc00d83bd077614643af9547038a16242238e4107721c8c36b802b0b62008c2cf8013024e1afc0ab815908de29a44c68e8b14fd05662d8859f0d7e004c011812715122adc745899e82af16c42cf86bf0026008c0938151859a586a039c01b00ae16c4011859f0b5a169c009807309da13cc092815702a22a5c54185931526149408a914c82af00ac23c847512610546009802300ae13cc09284ed003604e41db83b902a22a244ad8a850a4e0534947806716590546015813902a2125c55189610f16055a0a8c3b7077a4ac497584c5229501ce02b84f30772006c1dd976b0272015c01183b700260ef409284ed00e6054420586ff0e1616320a8c01b07720eecbb5805709da01cc0098023024a00ac1db83bd010e102426693bf042216d40e68d1108ea096c978407387762a247188a848037015c276815108ce00ac09c8057029213cc2028a9715122594098811502e224c446881eb02a61f5c3ea87c9108201cc3f489cd02b2006c140417180ae2a2400984f3004604944b2811502f6052454b8403080a23f42d883ad076e0ee41dd83bd06d629cc0b88aa30dae0b3451a8411082606d488c91551ff244fc89a82bd05761754026819a836b05ec209841111fa04e402b83ad076e0ee424d8499036a1c0c7fa9121223e01341e5819a836b126424d83bd077605c455186d70b62008c16688fd075a0edc58c87ed009a0f2c474819b805e5cf20bdc13900ae0edc1dd83bd228a44c489184bd0e0645220b8c3bb077a2f020a8c46702a2019c20181708143256c4b08a51014225040f487c0814300ac32e83bd1c6602820b8c05709e605241e181590502006ca038a5700561e2c09c8945138a27040abc1312d41006e02b801b0b4e0d3412e823f06c90546233813900ae008c1db8013077a13cc2028125029a256c58c8703205240bc25f8ff4829b00ac3c58139299a3b9408a8e2a818b0d3430982748057054402b84f309da05240a6802b027216c40118013059604940ab8a1d15362a345578969026604540ec96e305022afc1a680c522220ae451c415782a2015c27984ed029a00ac00d85a702f608fc02b84f309da055c0cd8281069a05c20cdc19b00ae185c09c83b707720c8c3d584670a46102c03383e11d1a24920abc0130046049409c8057076e0ef40ab417b8026008c092813900ae0edc1de81590c1e119c191815792ca2a243aa81150e06440a0a8c05709e613b40a4814d005605440cd815702f6286454b896504262a24099863712aa04549c2417b80ae05340a8817b0c1e119c1e1815682f7055c1cd814d02a2066c02b84ed0c2e00ac09c801b0b4e08fcbfd8277080a341430f876b0c6e2dd42aa8dbd0a7e3d320b8c0570f32185c2d8859f06ca1014682876f0c6e1afc386415780ae053430b802b0036169c0b8415180ae13cc276814d0c2e00ac00d85a7151a2abc4b4815102ae05c60ac8281047e0d3413a4157926a00ac50e8149153604cc09c93050f1e393c3f996a082a3015c0a68617027256940da8f5705010536015813900ae05440b883cd02f6053450e893502920ddc1b584ed153625a4557813303de055c3e887d5104a2264ad3821f13fa05641cd878f17ca15ea0a6c0570f32006c2d3823d0272008c00983b90776052430881b705f638f4a008377091e0534140843d1e5e1c0c0928c1917b61194508895b150629a40f784411a49053602b87990cfa18f400d85a7047a500427c8139053605344ee89f913e204bcac185610f1e1b3431b87d114ca281217dc0570c221e6400d85a7047a0bec725864f0cfa101452b42fb80ae0a041d893d114ad05ee1e6817102a2006c01585a7047a04e417d8149082a0564140843d02f624541bb892912222414099821f273105ee02b86110f32006c2d3823d0b62008c1db801307720eec1de8e3d1e5e05ec24782cb0e062f6c0928755142227b45348777043e11048e8443d836e015c4988a1902f6015c3cc8023076e004c1de8f2f09da27e4381821f1512049487844158292006c2d3823d00ae0ee421e8e3d28020ddc2768485143227e410f8414890b04e40fa936910821f544148485142652144a64485827216c42cf85ad0b4e12142c9970d1291121609c9500887b015c30883b707720ddc9e8840b09da119c1918930882b04e402b83b9077a29cc6b988110faa20a4ad38a9709d61b4c26f8965025607b40ab42fb805628740b881510272015c0a4837709da2a6c4b48aaf0d9a04ccac187d10faa2094420841505f50f3606183cd06ee4f4220ac21f13fa227c0ac43cd82e2054400d802b0b4e08f409c8057082a1214308843d079a4c8a242c41500ae13cc276814902e2054409c8a9b155e25a436681331a9a560c0ac87d113fa209469c443d80ae13cc276814902720edc1dc86110816119c240843d11a22a5c4b2813303d653ea21ec13903e60c8c0ac843d13d229644ac80a50f8e560a21ec32302b207cc9c487c30f92203c44d8d710aea14e44f6441580ae13cc276814902e205440158139076e0ee450e8415142628644a68611026207ccac1840b0fae119c24087c92712283a20ac29d054e20e21e6c057071b1c2c52b417180ae13cc00d802b0b4e08f40a889d1136605c49e8838c82e30e3c09c8057077238f4a0089bd135e159c056814906ee13b44e28945139a)) (q (ReplayFast.packedGroup 6 0x4dfca5b9595062a255c8f98a7885df0bb40f9802b021a0bbc15389cf042e57343b7956314363d5418a832104e602244b342f985f6085c9b08a7485df0ab417c42ed857a043417d8a710056272c1538aad0c7e159c10c82171f6e5734148892f075a1dbc3b1876b014607440e4956306e2285c519838f05da2954a5b959512c62ac40f58785105a0ae4902836310e10bb61c78219042e0ab43c681f1243a48048e9835f06c20bb417793ac854f085c9b0402b821a085c9b0810d05f63edc1dc802b075a24cc2388a748057086408695cd0ed6085c14881d106e21dbcab18fb7048200445ed80e900560ec4a0b901d054e0aac48b8913057220ac8c842a7843224cc51b8a1b076e259a015c3b9021a57343b79563042e0a440518fb7005624cc52d8a1b054e1e3c18f901d00ce355a015c3b9021a3edc3c5802b0552304a015c21717b617bc10c810d2b9a1dac14881d106e21dbcab180a30c7a3edc1208011203a46048e9866f00ce505c12288b709d200ac6ab882914962894ba28a08877304347db8241057a0bec10b801114e22ab449782ab075a40748c091d317b6019ca0b824901d20ec46af8a5480570af408682fb125e247c015891a876f0ae40359024875b0af408682fb076e0eb449743b7857a043417d847b08e629c21d6c46f123d0bd645f82f48743248c481971d126d0dde2d985a10d7d0d960f885048377027c0f281bb0c7e029c3a7880114c506ee53e81bb14850d261bb837b07420d2404f81e506ca29f4536875914850e8648f893b1256527c483437786ee247c49589071236245c29a814d133251ba1bbc349013e07941b28a6d148628a429a878d10610d9631f80a70e9e036452794f30f850d264c58995130e18fc053840f03e225bca37432388d611e448f42fb817e196468d42bd821a085ca1b93612b9a1d8c3b5829103a207242d985a1189e08641b882bd05f60c8c2a680cc864716840868217286e4d84ae687630ed60a440e881c90b66313c10c8371057a0bec3a5855a85f716cc01082170b12147c27784e10806101425983c714ae09dc4e389bf1386250c8ac8976857b1dac10b9481057a13842768403080a295c13b89c7137e270c4e989bb136a273c29686c9080d0af6a4180cc833307d423a82f8821b0af417d8a0312f604340cc42fb8c6e0bea15ec2fb057a148c1918e2f13ed0c8e15e83850a7e280a15ec37913be0bec08689e3070a280c3c18323057a243c0fc8de513ce570c471881d108e27cc24f970113ed0af6389810d13c61e0c0f882bd107e230c39886ad13d50bee06682fb070a25ea17dc0cd06f6277c08689e303ce27ec3c68323074221143f387c113d506660cc89f302ae0e1a0ccc10d13c6079c15e883f118621143f3884110520c8c10b81770a6e1c4417d93b3111a06644ff894705b60d2427589db2a8227ba191c10d13c6085c196832f062e251c4ff834913b50bee29b87f0857b04344f18219042e234cabc8315062e251c9f789da85770d441b241c18a825192086c2bd05f6070408689db06460c6c4a341c1821a276c15d837313be07044f5410d821a0d0c4ff838114061df415d837313be1c4c18a8219042e257c4f786c91f9a581c464410d8432085c186830b0ec20432191c219042e0c8c6f789da86470ec4191436b81d2094a191c9ff06e6277c11082bc85770aec17dc37f12f50aee15d82bd8702280a15dc1910042004415d82bd128e047c1b989df0432085c17d8343069a276c4d682b9021e436c877824322010bee10c82170fbe276c18d82b9021e444215ec3b105771a944ff4157831a055a140c34f0d7509a615f837084bb1964ba4402b83ea11bc31f802a84271bcc37e8778842301342ed824d1dd5076633a867b0d0d07362eb85bf049217fa0dbc5c50b7a461a0dad24d22120b8c8c0419f8da217b20cdc1c903a206ba0bdc17b0a16490c213923482f748fc924842d24610566240815882e314c42a4853d1c290566308864d1a01055e10c872706e105360f381e5123505260f4854108ee027c992413991aa3182050c5210a361c742ae40739a3e34746b28b0080af16441ce402b8f1a5182011cd531ab1006e2e3863a8027006c02b802300260524039852309da13cc09280a100562a5c5418157022a05c2015c0a10026015c039814d09e6008c09284ed077a0eec36b801b02720edc1dc813102b228d4544811502f61634385840b00ce00ac0aa82810fa20d0c4129745143100ae0158139033d05ee2d8859f0e8a1afa0b8c13900ae0edc1de914b224a1c0c45941598142015c0a4807309e6148c00d802b02ae0564a0c90ea8143015c0a48073029a13cc27684f70a46006c015896502ae43ac44b8855014105660098057029201cc2798023024a148c00d8139076e0ee40ab958302b2541a0a6c05709da052400d802b0272015c01183b700260ee41dd83bd029a2a5c55184f3151204944b28115092e19c4893914b14e61c2c381836b08ba102c8aa93d12c12019c332866109fe0a020a6c0730a46052400d802b0272015c2d880230b3e16b41db85a700260ee41de84f3024a055c0ac840b00ce0534134895b0b26258452484970ce24a343818a9c82b3006c09c80570dfe1c2cae0415780560ee41dd846f08f629240ac8157124a5dac534415994d60dac494415780561e2c09c81ef0262) (q (ReplayFast.packedGroup 6 0x35cc033802906be0d9e1dd867920390d7e10b8219142e257c54a802b0c8e23fc1c8820d1396089c15d880515621eec03487be838700ac0e18a5514e21e0c2b386471a2a211441e87cb101e2124208806713960d7c1bc8a3286bf085cae986cb1562184c13b41c385fa290c0e183791449070e015864705de1e040f98561014a0e4410c82170442297c1b389b9043e10448e491cb06be070a1b3c78103e61cac3098367071e15e21b3c21711361f24b129388818f01ac02b802b042e0dfc06382a10c3a290c52a85670c8e0de41c281f3144a298c38987810372282411082b914be184c13a8d55062a254c097838f2c7906e601583910432085c4af82bb1496297c36493fb2fa9031e0158219042e24bc48d829b06f20e14485891712761c4c063891312be0aec49389370d4a0d9a063c02b062e0ae40dc849e80d7015c03589a1018e0dfc1b140c7818e0dfc52d40c7818e2ab2035c057155a14dc0358abd0702296c063c0c728c901ae2a1946514b60dcc035453786c60e041b98abd00d7557c51b40578056180c302893300ae2af40358363053a50bc1b989cf069a0cfc51b8ab90442286a035cabd126626840358373146e139604f81e50056029406c87c510aa152ca2f406b957a26841c38a5b02ae1e0c15e8aa5107e1c4429b88c30e65015e3028a750c062684499837b070228dc1b18a5b02ea015c54584f115721394355832f1afa2a6202bc93313420794015864712ce0cb402b87dd108a1f2c4368e85109231d4098812f00d616d2302c6370c09187e30e8dbb0536246a302c6030c0918760158287053a36ea302c5b30b421afc10c81270916586a301c38506ee180424582192c7e5372300c3850199018e2e58ece80bf018c02f45fb813e217a271c53f09c517e60be81ae817b02f4012414b8e26052a2f3c177287a5394a7745e388e64f322edc25b0b7e00b402680d31e6a39122e7c76f0ec61c322dbc53f1c1d16d642d82268b17180c2c586008b63178c2f343d78bb6014c14483d7116a400a2d6c32f0fc116a619594e68027004c64345a7802635a20cbc013032d062e009818a80db004c036429780260a5a0bec01302f9167e0098d6e82ff004c0bf4597802652fa2cac0130c09164e0098e1a8b23004c434441f8026107a2c7c01310f515de00988528acb004cad7456380263bd22a9c01327e114ce00988f08a23004c9cb450b80264c62282c0130e3104ee009813a8283004c0a0402580260092281c0130b6d13fe69e907289f3085c52b82530042004427c84ff1916436227fc4ff0432140c124921f05b2495a281c4ff042e08648e5850185b2475a27cc10909fe086427c919304920da61b4917689ff085c52b825302da13f4120870307020d6a27ec5b30b421c0c35c44fb86f60e144c144f98432085c27c916d05ae477227cc219042e0b8c7e044f7925e07d47cd44eb86320cc44a544d183da312a266c76b0cf907560e981d4859f1e0c16744b58432085c651441583d21052255c64112390bc61788ddc8937090c2d441bd83ea06f224cc03b1d59104614e8d7087871e2420842698b660f0a0c2c18504d1125e01d8714890b1a4c2c742838b8a0a0a028c56900a1061e0c384aa88cb1e3c64b444780260a1c015940888831df4b27443d8f061cd220bc1e927ed10563c0951a88271e04b32441186765d4a203c6550ca10f8619694c0879b1e04acb43cb88ee58da1e1c6d91db50ef62a38c228777597c58943b98642359a1dbc17327210eb6112915f22f20944800438f8a7e298a1b1c02b06c60a841528a5a86c74d5c01540938112024a1b0c4032905049e0108011024d0bee08b892285e300ac14d829f14b5080e10185888387205440981c305e21d7217cc2fb0a860be217dc9950a52266a17cc53715410bbe38787110e265c92176c83d101e21141c880a503e2236417981c2857b1e0c68a8e43120d0aee10c8217068e1f7a153c82314aa07bc4a9410d8432085c086414b82ea39e2086c3430fbd040e10c82171bdd00ae08682171e1e00aa063c01f0b5e108429385410a7e2a944d08c6d1579028e3b181c926fd024e10b82ba805700ac08682fb057a0a9c249402b821a0bb40158fb7075a0be423882a7126500ae176802b021a024c10b8fb72b9a0a44485876f0ec60724ab1891301464dfca5b9595062a240c8f989368147246cb51891281270bbc176802b021a086410b95cd05221dac0e88371012626d44dc837f070225dcaaf89d68127043401582ed05de0d84ae6876f2ac6085c14881c90ec618f49b080a3143628243c5937f296e565418a894b143e3f0c44a8ecd10ca105c04980c7005616cc10c80210b42085c008960322d21af409287b6818f3f0c44c88cb029604c416d8db8812700ac10c8217240a476c04986212655028e086802b05da0bbc10c95cd0ed6085c14881d106e21dbcab183b7144a040c18a82b923b64644051895306ae47cc30b926d0b7e175c2ff88ad1f2d028e08695cd042e4d8417782ed076e296c10c876b052207441b88a250f16040c15c9205062a0e3c051863d03e615841a88a5f105a0d8c06384e91495040e10b82732bc6022403389530206185c52f43b7ab9a085c14881c90ec652dcaca85b3043200842d0801106fe0e0408f86b92c350d86ae6876f2ac6085c14881c90ec60bec52189bb141a) (ReplayFast.packedGroup 6 0x50bc55e89a12ed22ab2086c0c504320432034c06903830e0406641bb8432487492682d9230101a6174809302160d8c034931306ae053a034c0ad06c6042c0dc809f0c0226840348986837308640c8d063210a0b6484a40ad89de02b204ec355262a053a049c19101260272086c2eb24420b7c8bb409d821604341b180c5043206449ef802b037213c4004821f013a286a0dcc02b0372087c5048069143506e64dc8069139d031610c82170189055e08581568323042c086836302af0864010801102ae46248bb82db21b2047c0d69063230a064421c917a832316bc1c28c9882af055c092895c82af0b6417181252201031e10c80c6821b0e0400c80110762049c045810d021600ac10b8157053a13ac52b870b029d055e09383b1021600ac4e789d7054a250c0108011137e04943568115221d053e10c922b22f2053616c9218824f0d3430b95e2824319342408d0482171d1c1bb40db939611dc48540ad815a24cc23b8aac815b11e423a892e813b11ec50b4009939e242c23d89ca8003002400080ad0139031e80087e5203103168e5850122bd02b62d7801f084216cc10c80210b420044277846d09da502c05681250d7a29e447486ab084e08648a4926905ae46da056c46d14cd0276236847714e101ae543846914cd015e30a95e2800302b4483809d00d624ec02b8933005616cc10c80210b42085c0088001018a572c49b86b91206047c352810f018e43d458b4001813a01ac49d802b123e191c004800101b60dcc48b40db8432085c06c891312be04340938927126e231c364964281b3242c01582190032085c008821f04420ae449b91cb22c20ec4045882a815b0dfc04ec91f00ae24cc0048469125e1e7c04e8379122e246c035893b123e00242338e4d032a24aa04ec907123601ac49d891f001211a449784ef09da0e82035c923123e00242338021003e16bc008842108d224bca41849d09de241c090892b120604442a3840f0e96451a02bc32300130274004805700561e2c03588bd27c5027604e893b015a0e0448d40ad80ae00ac06c8008813b002402b802b013a02b406cc2a305f902b648d837f120e0364aaf8916813b002402b802b054a19040f985b680d722746a0405780ae002432e80cc80af0e04015806b00120a9402b8641070a345c4c3406b80ae0024483806b070a24ea035c65d06fe0d8c48d877f005619045a28219042e0e7cabc8315062e240c9f7891280af00ac004865d0c82015c035891f125e245c2b380ad013a24ec3bf810b06c6036a085c77f00561904104810b118e049c48982b9044256b449b88352b2a204c475890a824f086410b895f020604344938903126e1b2419a8fcc8217086410b882f2ba656b415c891312be043449386c9126d036e0ba802b015a159c10c8217029a246c1d18845107a3a1440795d302560a3436182f30626244a04ec175005619741c08363029a246c3c683a305f621143f3886d2dd101c62ff8e5d00e101ae0358381005600241528191043201a4093809d2202436416c874712b9027608b8a4680d700ac004806b013a237c53e409d83ca00ac15281910042004404e8ab5285e036c27e810b0762047c06389708217275c32e821701d22b041dd87cc81b706442d980210b420044a6896b3023e25c435c80c78432043c052d10f22020b6486c409d91be00aa04dc11f12b901ae0158009054a06ea034c02b054a190468b40578012055c0c8865d06e60d8c1a440098056015c03580c700d2036c0048a331336055c1b9837b03ca2a8452a8ab50e220a8417c94d8801300ac05281f3037207040e1838106e628a451f86470a8638fc5a98895112e203c432885529da042c10689b5053a053c6b9809b013a0022106c217018a572c51d972b129d002647b802b041a085c0298009100a202c142828b053a26d411380c52b9628ecb5c894e838707cc512815706f6293c7688a62838300ac15081c0837300ac4c184fb02ae0dcc4d4898705f20a84a3240db80d2031c02b8907125e245c06cc157125614ac0bb837306f6246c49d878f1cea56e41708dec80d3031c02b806901b2241c49781b90385036603480c700d60ac415e839b070203643e288551186036c4d487130f0214fc39940db82ea5f2206cc1f30056029406d80d905da027c20842ed80ce085c1b342bd86ba031c1c3863700d50ac60358057056218dc55a42b180ae01ac0348a71018e266c1588a5502ea00ac3238567057a0d7c3c1883d05da574a158c38109ca2ad2034c0c700d6015c01583910432083410b82b1053a0a8420882ef14e223fc4e58a550c8e0314ae583811562258c55a822100d2285c4af8a94882300ac1c88219041a085c4c588f5130e25dc3238381018a572c4d489a5127e0884034897f12be2642177c02b05620a74035821702ea0bbc1c0955f13ae03146fa8ac085df00ac15882a100d618dcaaf8a628563031c0358057120e24bc0dc82b10c6e24ea158c35d0e560e1a0dcc3812abe24ea063c37f018e01ac02b81b9125e070e17e891a837306e40e182fd070a2ad20e1c38514c506e601580a50432085c0e1835f0ac207cc3c0838f14860bbc50486470372257c4dc8a4b0af60ac444a8669042e0eec12882550c223efc52f438f8a7e51921afc02b042e295453887831d3a3454422883d0f9621b4407884918ea)))) (q (q (ReplayFast.packedGroup 6 0x1faa295c40b0a2f139c1db4511a1f243f421690fa86130874022824706120bb4281450185da548214bc017052d13ee3b4875f0e1913e686b917505b645c227bc4d7280913c61d090e489d705cc24944e5828a06ea268d4eb0b1508262cf820889570a24a9e449f840a039224ec2ff2bcd10f602585d71c7510460ae816903750e7e106823e86d30e7c1b444018802045408b8ac488032b4c0878aea87f70b74170918887f30b748c043ef863a35421f2c1cb03b603921ddc1970a310e8616e82e1237d0e7e171895c873b0aa414f8d228723145c0ea438f832e147a1c6c38d05ba0b4488b438da24a0b5c92c437781ca3894083856486eb10b421984c325b90dae2e38f0c86cf4224918842b245d0d8e0e494c486bf07fc05981ba80c3018402e81ba86bb16ec78f434988de2b5a082c1050d2e3d1a191c5bb264d0bee00e812485f3175c67f42f585ea0be48ab84c322690be625b84b922750bd640f915a817f02fc72b40478daa5882008c0470021017e023805e85e7011c2d841d9808e0762109c04704250bbe0238d8285db011c6e742eb808e37ca15ec04707dd0aee0238da28573011c2f9417f808e05fa158c0470d1d0a9e0238686851b011c6e0428b808e1be2142c0471ca904d6023813484c7011c3e74251808e300a123c0470d2103fe02380fe843f011ca8e4055808e0152106c047278d0826023851083e3011c9a241df808e4d920e1c0470ef106ee02381de83730c54428826315e9000e0f3800327fd05de23d8cd482b31fdc3d6826e81e305dc6f6408f8b3a1862046c0f10119011e02395f5011d049e077811518bd0486005953e823f00f40448eba820700f408f40db8a5230ca02bc0571ba503660fa86c90b59031e5b0853b16f1011eafc804701b2031c7c1843308063ed206cc42d018e011c21484031f0d031e1fe8047abf2011c21896152bf2011c218842907ee3a1a023c0472be23e0a023cbfd018e15a42b7804701b2124c1f283fb1f3e394c06188271de103667da86651e6d011e02383ff1ca5011e5fe80471de216fc13083f8818f040c3b987650cfa031c2b7856b01b6107406c80c70ade15ac06d841d2be104363fe888e8207031c2b7856b01b610741fe8f83086619e47da40c7820610c4063410b9d4222c2081c42d08521dcc3b28f8707fa19f206dc5a30b5616bc2c940d987ee3e0a063c3f72c29031636886cf0b2502b631a806d0c12164a04ec54d18b101a62358d0680af11c42398dfa80330cbc352843c80230e4c3d0868e80130c5439f83268003049c02b80010012042c00c80110902027404580ad0376031c034890b019606e2034c0c5043200840088251048e01a48c4917706b60b6c59490d8815b00640088057013a022c00080090902042c10c8021042e04341bf80ad023e586c069890b1206241c1268259021e435204ec12700ae00ac277809d021a0e041bf83730206048406c829d13a6036c4eb963112ed036602b89131276036448b41218056272c14e892e813b13bc02b810b0056031404e81211396087c50b412180ae042c062809d02420004004848108ee06ea04ec00909de0004240809d0bde049c10c821727de040c09b831506261b0c0ac891b09ee24da0acc21704324fbc0858001001212040dd809d0372032c063840102c610d4474409d824e015c00080090c9a042c10c82170cfa536c3b0810d1a1602720a7cd090625049e000815900110486015890b043e244a086c02b050e187a056c10b043200840088b290361015e00480010242002410b80570c2a5f3a034c02b0432085c0a780690512458c8f382d923b1015e05680010012015c086835680af015c00440ad815a0004004864d0432085c4af81270386120430a80e904ee1dec3b087930f3e019cbbb82a70256075c23183c903e2297c8c7896a83e307c45258b5512a507c68c7844b12e1070e10c8217068a4fba093c009000204363d080e98c9a1204a5c40ad80120c5402b409b88ee0e3a049c2e32221016e02d802d0fea1fec3fb93290f761eb473382e900e101a610c920322e60b6490640098216006410b8011001224cc03489370126026c48580e903e2022c52b409b812600244998069126e1e1410b80ad0136246c086827700ce049c0e0c08906ad049e18a8219042e257c1a289272cf6240a086c009126602b4049831500d224dc04d891b005619042f782f481370cfc1a5891301360e0449d409b82160864010801104421a9448b918906ea026a056c093001201a449b8363067e244c1c083731276088448b4093801201a404997090812578a049c21706d6242a034c0091266042c0158219042e01a448180930fbe244c18d814f06c60a7c093890a812700240348019042e0044049890b01160e32049c315069a1c2c0048363123601a448182bb122604bc10b827700ce1342034c009021600ac10c93df0762244c1b180c5021a087c0a783511215002610c8217012601a40e18009143e02b49f7834513a603a427c415792be0d5a004c009015b070c0ab40098382070c0498219042e02b49f7834501d213e427789b91396002417e41f18432085c2fb8d6b14ad02b60e0810b038601a4049802b042e282450d809d03e20cbc1ce8843011222e413b80ad0bde12aa0e1c069012600ac1b182a5053a286c4e78ab902060cfc1c0837f12ce) (q (ReplayFast.packedGroup 6 0x5124aea8253030e0de400f873f091e5a2c1ff855d02f61f0c1bb418797ae007c39f8187262a1ad238ad31509fa3d5435f46b5803e1cfc35a83868d7f333c6588cbb04423342341c68319a11ad6317801f091e0ffc9d88c0d045919869908b888c1748942d9d223086a421a1bbc77324fd061e31a8799003e1cfc247968b09ce2bdc35a8b6f099a19f40718e2507fe1c34326807500f61afc34582530d1a061c2ae851d2bee0b440bdc32102f5061e31a86bf0d1a16cc34580e307fe0f94b6e862f003e1cfc0fc93b1030e0ddc7b98c0d05a233041908cb519d2233c67742d19b2a08b422d853f05a249aa00fc637003d179e5ed8c19084e31ba2c8c5470a9637fa27eccb519ee33d41108cc0878f181c2c9401f8e6e007c24880e302da13b41ac401fad161cdc00f424f83da05120bdccf7175e338466596f3186905163c1860a803f0d643858799003e0c5432e80c3091e2bdc27380e3099a389435a862f07fe0fcc1a9837f06e6127c2ae8c0d0a3e093c0a2817a849f314c6428c5b119e32220a2cdf90a7e4b2c90991f917b6037207fcc47053630d2035cc1d173230545cb85e680a7579c13b401f97ae021c31b801e80574f5433093fd05e9007e5eb816d06b2123c00f402181fe0baa00fc0e309ce1e64308867d0c9a2bdc35a84cd0ae2014c00f8021043216cc01597491c4a0dc4127871909fa2f6c1ff878700d60f1c9de855d2afe1c6c3aa40538f32184433e864d00ea5dbc03d80670c961dd431a862f15ee1ad4266871d0ae20c542c9940b0e06093c2ae8053040a54bc0728145030e3034abf84250a7f1f849d4871480a715c42ae86352816193432e80c32ece1644234853f00a6492229fc53f0a7236c2029c4690aea555402945919b4a366c5f48c630f0253da127c37f06a5014e97892cb218a47e49598e2300a610bc12794ed1005061e4738186828b1dd40eb81450b6a00842c840dd85120372106c21d008a085c3cc86b5099a2dbc3e3820d0e1a1a3409f456d8ada070a1b4c10906d1203eac282c6901720042fe48058b162006a7584968fe7294c0ff806106be08ea24dc22522f240141269162844b089424d825904ae404a121cf2d04863b723f8c36f05910e96030823a83070e945c54181830606023f7c5090aa91c761cd83528dd312a420541d58e3a070a0c0c1d303aa060437447edab6212c437c47eb808a08323f4c6f9058a12ba04bc09700491f963c1872f29aa55e23f0d2b3275242b23eed59b185d02660e780990275149e293854118651ece29f87b2830f00947ec81868fb3062c42b4779803a3f6222dc45b0ef241a23e7c427217d04be09796e28f9b1e04a1c47cb99c23d3466447c78f322dbc00985cb0e190c865d78ccb064232d23e2ccc9064232ca272ccc708d2332a214c437085210cc853405580aa139229ec53d0a7630ea3e1c5410a7230ba3dfccef0a6a30d20dcc1b92b250fd667e8bb519a2339c676833b07e91ed6161856487c700541f147b38a9630d23c9c0b507c51e26198832b06662fca3c3d3bd0a411de622d8c1e8ee7315c947843521411db63278c448b23164401280ff0b1d1da65f390628ecb45ec91c82d924351d7602f86908a4b1494647443d84aa10f23adc3970a0617fc123813e8eb32f445f7475199ee0bf4668474f974e0cbc5d9474d976a0cd467e438b8a820e2a3a4c5df0dc11cf61b38435084e422a39bc08717ad13c618787330ec21dbc98f43a189e20e8416f91508e6b14ec58047338bfe0c3a398c5ff29551cb60b383568e575ef4a3f91328e53123cb7f472386c652ba38fc07529491c6e8788661241d1c664da89d7139610544bb471799821c4c67b46b98f0e1df470c45c98b920a9c35c46458eee23a47d281b083bf0e540e181df0c891c5621390bc8dff504438686d5047d1be6393900c8de3070c374c2ed0e5107662e581d90d7d1b9657c831b158d16d600a85b48db70a0c47446858d0a0bb2369c6a51b891b1e6918bf51b9636920e5c1cb03b6037a266c75f09991b161a68566808f1e7402346bdaafe22ea35bd57f188e152c6a1423780c208da358c4ed09de0d62353c1f9035d1a862ff81c2847b0e64149933100ba08f214bc015052d1a7e8cf918b05b6437234ec66501a62c22348c40b09ce5dba347c06f115e577a343cb0715be58c4585468589d21b82341cccf2cce2e9a33fc64f050e00ac1cc87990b3e070a338cc3b19a22ed467e972119ed08f6106823c8cdf0b5c17192068cdb131426492168cd3131417a466185ea13249ea465196c6128e47493bf05ea0b5c25146478ad64c2a322c7210a050a5e00582968adb15b436d850287df0fbc6e2464395d62d0c5b192a516d118f66d88da91b4e36ac5b885271f5918ae0f78d8a8c432da45b38b2704422cda30fc1b12326562c3bb452989fe426416b905e818f031c292852916d118763cf8d908c3351ac3b18f2e8c272d442378b628c1312fc26490cc8c0b03fc9de4603a0a6417c25e90588b0306ac2c0820a8bff1b7436c85028b6f11d42db45f38c56070a2dbc47716b116d600e814481d7033c06980ea8b63032427f45af83860dc412386e08b5b2e145be96cd15e51686b148b9b05ed15e639d8743038515be295974306ad15ae37d8709038515a601785bd2b15159e2cf870c8ac3100c071454d8b561b8417645378bd2) (ReplayFast.packedGroup 6 0x10bc837421fa0d6468421c91b281ab03540d0821e8c671b6436e85928c5b0d0cbc745ed85ae48621bec46b06f90ca63be8328878307b41e0417f83ee05fa00fc271003d10a623384288b2315042c84563866a59821aec03906b914ce2938562848b149c2994243848a090a2cbc6950fe114c63c286b886bf0e641af409d8f2a0272293cfb70001147e0408079010e000401244418c6618b400480010a050f8610e87ea86fb0a8c1be432986525a3a1e0c64110b10dd61548c9286cf1a9422042c18a62387a145c6230515095612a87fe856b440c8bc82e3245508368f591e9085641e2045c635001200042c985530bd9004e04580090f32184433e86490c9a5d243b6863707fe13b400980f786fe15743da853f004f55f43d98cf68027002404580010f32184433e8635002618bc266867f0c921934ba483ff008205ec013870309da1db437186370cba1ed422d83531d6203dc34b96db070e3d9c2aa84290a7e0dd414b40f7a3262014474408b80121924204820d29b61934ba4876d0c6a0dfc1f983ff004e18dc03383730115035608180f7043d022e00480010f4201b41ac8c7729b619341cd83150f6a010422d84f52a76148c74b8123056a0b04b0d80d511d20b5c04542c18012197415b869721e2035439583c10076126440c87f71c5a1eb471185fc81ab349c190846d01aa0b02190c40116162b1cb2e8b0c856b334c6728ce71b3e1a949dc4297a2660b8c95b420d86b6009a0c3c5910a8a325205fd57d0b2231f2013c3ff004d010639e8367247e10bc8464027801210242668b6f0c6a18dc3248001017e009c3cc84ed0d6a004c106867d0d1a3ac4129864d2e921f7c020837f26fe15740e2851f01ff061c29f404184a60024116845b06421b9423b838c804f002420484cd16de18dc32480270f420dfca6d942f26fe19343b6974906e60714129978f09fa157428f85270a7d009e01386370082009c116832708b602fc004840916de18d431b864900021e7c30e806d0c961db409f82530b2e1a343a68489007a1ab470483a105ba022e21a842720a9010611680090b2a1e24bd8874d0d061d3c23b9658804f00243248fd91c72022c01383f31cae075c2048b6f0cba01041298311064e1394157821b0fee1eb407f818398164a0207fc5fd04de175c8f04041801219247ec8e39011600f400784090c9a19f43bd861d07e6395c0eb840d017e2dbc317863700ce0004aea948b09e216940c1860b059a0ad41bc95c106ee148c2838041052e03fc5d78ccb07c230d214bcf4d08ee2bb20c1c64d0c3a18dc00482b50b2a5ec423b83a0817f193c14980090c9e0a5c045803d081219f4a6d862f07e602fc26686350cfe2dbc028944703ae18bc32780b700120004116845b0b2a0c9c119818309e2164c12b868d15fe0e820c1d5ed0e7a0b8c0c1924c8c9300349c940c1818206ea248c7a1276905ee640817a891f48e48bd82e3220905ee0bd8cc8842b0e84ae0417b96020a8465240098c6e002200fc70b2a2500260bd849101c605ec394861d0922021c626864909de13b410a8c0d091e007c004822c891f05ec24887290c3a192410a8c0d2dba3894a2482070c96021ca0e8635099a2dbc27784ed2b7a1134189835b2a420dfc290855a8583334c5d48cbd185a1ec466d417b891e038c409848f02f61ccc36a879905821cdc33e96dd0eda0c4a409c6110e652046196832b175d200e5728dc68eb3492481f825923751cfe18796cb027516563ac85948e671cfc5eb430b8e66085c185473f8e7e18d4317817b0582200c10b816d27dd200e0b687308e7f1ca4160873702f6123cb6e8b6f061e0c4c3b694db06b514fe21492d9218a10bc9594429885214fa334c4bb0cd24af2244cce519920cec5d543c78ce619dc2f0875a85830b0471e848910050b06b45863502f6086431785ff05821cfc1e386b50d1a123c009473f8c6a086431785ff072e19cc33b8679048e5b742c985e106210f1e5eb944905821cfc31a817b043218bc2ff86370e6e123cb6e84cd0622522c2d283c68eb31d6419b833d1b8916566658cf506762eba272cc01232d112e8cc8d9f24f50f1e03d82b50b2a3aec1e387890e9e0e8419684e4878f0ffc22583c70aba0dda07fc1bf01fe37146da8bef0da62c4207fc0ff053634dc5e1444b837e19c422595c08b2b389403d8075043207e41bc93b126923f1c60685210aaa17e21e3d199244a096c94842c18c6a05ec10c862f0bfe0e5c1e382c10b2a1a540f842c182f60f1c70386350c6e0864247801301c60b04161807b070e15949d847b597b6179c39e43c782f608641cb87b50ce619dc12383c690070fcc07147b582f60c0417f8635043218bc2ff87370a1e1e842479379093e01b403d87b48fc330d467b8baf2eb233023e2c6972ae24d223dfcfd92bee00749a146d38da6371a3c1c3351b5d1c76197832d181110de904927701ba477a1bbc77306ee10dc84d417b8e6e18dc0bd4101820206ea0bdc17b17ad092e3e28baa848b0114122824b1da90c7e19b831f179d1c6eabf8e748487090c02242c588b6095c39e42bb8576164a0bdc40902f5061eabf87be82f72f5c0c3817b003e1cfc98a8635091e0b1238cc9b1062e26e2162c799003e2dbc2668e250cfa1ad41b882c5274a0b2a35ac7990e19112e3d984e51e9a112c67a417b803e))) (q (ReplayFast.packedGroup 6 0x192418a80a700ce103402c88230de613b43d18e611c9a349c0f58479064102ae00f8013081201ec1f9956b0c92029c2068059058a1bcc276953b1cc24e846938d7e80b30e4c02c8537291631146d9879703a901ee0538025093e01d60578fd8804b029c3248fd8803f029c1a9839706b61bec38482650e06007c00983f309da139c055956b02aa5b7403a807b181a001c25a93b10caa3114a97831309620b4414f88a910261504015855d0aae106c01282c30b4d0b463aa82c519c211d4671415581560d6c27683530e06007c00986f31d620aac16840ab86b613b40538353072e1bec38482650e06007c18a801300ce368410780ab084210740f6801d0c9202bc9d88c8306920dd41548f0f2c520bfc0aa86f90fa61f5442a8841289e37ec6c787c119210d2610782d1891e029421a82ff0ed10b163b484350e6d0aae1f9956b0271099631485f2844f02d424f40d58e56035207bc0f717c1088e6708ce308f62c02089c2c3062503feba487b081ef141c3aa40398f6a00e401a904e814f004c1688409106a0ffc053807b04ca209422d825b01ee50bc7978bc70ebe03341bf87ff18f2044c07f40f780260b4420483ff04ca209422d85bf106a096c1f980a700ea088c10680f709da54ec1ac93a119ba1d2c174880504361fd49948d27044e4b3207bc38101ed099600982d107e6029cbb583ff04ca0c54a1782c5041d099600982d1081220d41f980a72ed601d41ff8067045a10a411185e7041e13b49d0874b03d6349c33290d308564ba2111c205284a0e4c29b8bff291615e46d941eb976233ec67c961319c5029e1ff8265014e0b4439581eb07061d1c08183a083d7116c1688409106a095c18a942f06fe040c40f83a12c160e32053c3ff045a09941ff82d1081220d405384ed2a763ac474b83592a76586c17f91fb08b61d2c6938297039b4b7421790c882931e140f59718814f099400982d1081220d41f98067014e1174ab58c4506fe47ec1b983810bc62e846ec878b1dca035e08a810f185d029e132872b07fe004c1688409106a019c22d882504b6035c0538b07054a0dcc0a4870306863ac4155414985a2102441a845b104a096c2df8cf50be2052429f838119ee0dfc3d9414986b20ba422d8c83100a086c3fa93290446083417f83490e8a586a053c3ff08b6096c2df872b029214fc64180a7100a1b8c30d821b041a1fdc3d681cc829314e46cf812da15210c495340a786b20ba432f866307fe116c12d85bf0e560fcc0338c83100a086c3fa87a9265204b45d98ac7175217c41528ecd014e088c2078149041a2eb45c38551069104b677294cd022a04c40968d9f07aa4a7a06bcb0919e62ec466b81f3014e1bf40aa87d70f920dfc06b809f186d1bf61bf84548c371c0c1a1961b279616947a3434986b21aecb8942ab858e586a132c01305a2102441a83f30c360c54a1780a302ee09941988349019e0aac1bf8eb10b42417230dc3ff045a1cac1ff801305a220d4033842919061bf427693a10e960dfc30d8d270642033c23c845520bd1bf639584291906004c30d86f3918211dc23a8b088c37004c1688409106a377c30d83430e9636cc9e5461b86b24e8430d42dd85ba3ac488443fb87f6436416f910e8147117c051845c83f745fc171910681ab0e4c08181fb01a90f963a3977a85a310241ff882f002620d4418883907ca095c41c874f09da0c5437982151906048c07c949311520e147b982d08de71bf437985cb05da3a4a12bc26504ae46f241cc07300463ac408a913320ae10bc8a14831905e1d3c2768013106a0fcc418976b102920c609c802308c20cc40bb482f87fe08b4009835b06a61bec1cb88391d62320c09196dd00ea03e49d88831105d210e0aa81ef2da920e61ad8703106a20e41ad86e306a6586c17f91fb08b608344128805039a20fe2df8f96907b10bc9624825a56a209496d483b80e6008c08a961b116612c48a5483986b613b43818013106a0fcc41c976b06a6186c107483986b60d4c381813908c205dc30dcddf08b60bfc30d43f987f2442241bc4b1014920d61ff804090670b7c926483183f21bec1a9831317fe15e2417c313016620ba3c4c8332ef51d3e3c4874f065a0cd4667482f9b66522a1a4cad906922b42316c79d0daa18b21b4d10905c64932052c369014920b6945909a905732ec1518c9e900b00ec40247b9a0961ee426292fc8eaf1d5ca6c46a1872e1a82414d237212610d49254825885e431a411cc6f163610d45ed481f8aba51dc07f481d981a127a3d8c89303850a7e3d8829f0552326a1bac8a9041e36841ba846917b10836106907b085e47d240cc78510d520560558da1066e083a409cbdf16652016019803720a51ec63d88c688fff159424f408f8b4a023a18fc31f19a10c966648f5519c10c7e1518cac8497092c18f8d4f064a2dc2293c52705e105166e181451c311fc65a187ab16c51cde39b92368fd731cc57884711921178e61b8cfb19e610546614177a7ae358c9eb85e302ed1ed6844803122091ec664d829b18910a7e64d829f187d1e9e96184c7257d1cf60b984a88e6f473c124917a8e6716ac3d3472b801e4f3a394c4a90dbb17ac1db4013880a004a186c24706191ae617f824701151a5e91c9247085e425234ac5bf04b62062341c42f20c5087e10f8683234e10c48344683885a) (q (ReplayFast.packedGroup 6 0xa120c1c01f04220a24317800900021e6431a85670306198431b86e30cba076402280051eea3b74268849884ab084413c801f0f32002400083930c5a0e041b9837f0c6a18bc2b381b90d36157412a8009000218bc31a87990ace07641b442898422007c3cc800900020a243ef86d50e1a1a343e383ed01150a2610882790cba0a240098661036d0a2631a801f0012000410887990c5e159c34d863704f20dcc1bf81b905120956372825508ee02a418d84131971103e6598caf1aee32e212accb506362eba126c45103750846308801e805f2c3458396cd15bd007e017801f04f21d3c00480011cda071c01286330621007e30a801f0e9e00ba00fc02f001200043d085c70c5e0894139801f0bfe5e3a017c65d049a19840c1828907da08440179029086e426a017c5bd005e404c81584ab202d00be2de802f019241dc12a9082805f00bc2de8569087a4782108d03323ca428c943920b01920842144c6610cba06de91191cd245245e40db85d71015093600486790c2a0f4c305828906d2148c22680a7814e093421a840e849b3fa41269076851318dc004837f06e6126c137cb0715be2c3420a8afa84ab0a2412a410b821609ba238cafd1eaa2c1a22acafd160e37245864437819210da226cd8915f910de053843683072c8c32e818309ca16fc2268e51043502660eb8098889b1fdc3d685fd0bae477c8f1843520ed112604a81ba886316343e5442d882a32b2214c42d08522fba216c335065a3712214c32f18350096012801e81b7150c06d442395fa39d4583438b985e33241c58ce0867b122462e8b71067a36ba20ec2b10959103e816824d23c5029e9119029049a477a009c013014d0fee67a832f19950fe657f8c0f160d0f961f083a487ab2f2c58543ad804206ea112c3ad093608948d743d3a74e205c9124349869233e21e7c5ff03bd0ef62f088728723070c17986e0831f005400b818f00bd0e0e2348ad086ef120c6a3401f803e2ecc18e8ba2803f0cd400f40e59022332a053c0a701c90dd60d08060866319042ee42cd81fa0b32012c331066600921b4c3770ee649ea1aec41f08b90d2667a847b161505c60b8853b0a490c8658b866f09f10c6623c93e885eb0bd423b965a85eb30445a4425f97da2672096c4290a7e097c09642dd88d611e45a842db85da006a0cfc19f05b62dfc2398de685b711bc23d8b5c85870b0c8d3409786e2061404b42d1877a31f2162c46b1ba50b0e96082d924bd0aae23784488537190431f8c40852f10d43e7409b9602339c664809b19c109963c5877f1bfd097e21c8c3c834b06ac0d281ba8467189c1da42279992088c20c8ce083d7133ca16419f970638642388de882072e440818bc505362fc2080c14107e6137a07ec0fd020100ae01582f5098e19a2081c2a911c902a60548bae81cb2e8c18b8ba6815302a45c340d5a5160f3c416842d213902a65d2955f1769029e1988dda80f708cc0cf407584b6367a02cc265083900861c88020806b0fec15a4007880a001a012c31917a9007e198831b196d004e198832b06322f32003c3ff003e029c313881d0e56009418a80a70c4e007c003801306fe0e04081977b042900960538627003e20740538627004a001c0098035081207aa01ac4090c9200941f9801f000e029c009840d1fb210fc06a956b00b247ec01a92b5253e468c85491eb01523ada01acfd9087e189c03a91bd20da46b48b485bd006a10e41e991bb0f5237445b5884b17da0f1203acfd9087e125c6cf87f50f5201d403d8439098a415a03dd1f907a64b2a03acfd9087e189c6e88b6b21e20f4c89e82e32599009600f80a7004a127c1138074804b001c012922505ba4602012c0070026007c20483f3247648c48c085c5014e189c3248421084610fc06a956b221201648e98bdb07a621743fe94de803f10240538627004a1d3c18a8013003e0fcc003825700f65b741628421003a320c1f28214804b1024012407b8c920aac7ec4025803e0fcc00380a70026189c0f5835b06a61b8c381807b181a03940fc825f234646f48df91ad2a5e43941ae884d0f5a0b6caef80252321097e0098007003e0fcc053862703d60d6c381807b181a03940fc835b0e0654bc14b825f25ea0b8c8a7425f86b61b8c1a9825b092e1fdcb0d87ad05fe388c9d741eba52249ec8cc877304b62dac6cf9293099212f48928e5f251901ee2738eb11075007e0039181003e4234053801317c6189c9248b6b1065007e00f80a70c4e303407281f9000e4604912835b0e06048c1b4402585fe2f6a00fc0070e56007c64183f8803f1cac003922506b64604912870319060da2003c3ff0812007c12f82c304be07ac1f980252dba007c009807b044e55ac00388a9089a11d45e9407b84be004c03d881484bf07ac012801f014e004c03383770a46189c2728c0d1a52127c07281f90306199412d8bb1199a33cc22a878f108507ae01296dd003e029c00985b31052189c0f58c0d04be34a424f820f0e9e0fcc162d56b000e195422685cf0e32142a012c01f0026009416283f3055655aca1786f3070236cca458822858b007c00985b3105207ac12f86f3058750bc276874e83d7418c21a917a83ab11ec27e4155a0961ee43d340aba2f217b4881401f87fe007c1c9807b01563894b6e82050ba502ae009801f081201ec1f9956b0156) (ReplayFast.packedGroup 6 0x464c474877704ce0134347412b9e9e3c1c0e584f302d652bc1af80b1029e204c09593490055053e13b8345073d04ae178835507ca02ee2ff814e811b0294a7a9349090614da038c6db0c890186024806080cb096c1338fa080c301840468071017609dc10e80450816019462f8d35093a579cb0d8345068e0c1c077807d09ea18ac2bc83d9033d019620580650bd605cc114856e817701cc09c8173081604ac02582910526135c05d976e8257102c0b9938f0bd6501498e852b09d21e6a038c061011a04ac13b81b3043a01142338fe3062a13ac038874b1e12089c6d98f7703560d1414640719a6a0fb413b821d008a09042338001062a00ac0aa81050eee23a40d885d50506013411582270c7218c439d874309260f8421f85031eba0ac442e87a900fa1ef4455834700e108ae1208315028e13a41a293bb16da2c3c3668b9e836713ac62f412b80c213ac09c408d80c20c54a9781670342069c1c2808d025609dc11581b31a6a03bc11382fb0c56067a115cc5f036708a4115840b0a2e0d5a095c16706b604e409585990a550236a978385034e059c030831508ce02340d982279a6a03bc7aa862b0c1106cea9781a70b7902362de8c5e80c30c54030808d036a180c29181b3048209dc052848f020a1d543f8861b1b3e032c80041b3814a102c0d9875509ae12c20d9c223271e295a046c0610366090413b821d008a02343aa8be10e9615747bb8555092636cc0d5850902e617cc14687a52fda0c1c0e18453034902367f18b210c360fb4052848f020a0ebc6cf83c5230645bc80090d9011a45f20d9c1b30eaa2f843a5855d06f24d2405241b3862a089c52b80a505fe06ca030d52f035a01843014375abce102a17dc277043a011420583db0be61392095c40b09ce16da030d52f06f20e14030812b0e663f1a030d52f070a069c0d081ad04ee08740228061092636cc2de823f2fda06ec22894f4825754bc1bc8385034e059c18a835b0ece0d4c37d812a8183018418280c08257119c0848db30b7a0dd452b8313064a2e543a8812b0c561ab42a2846505f516de394862c8aa717f42a987f108f237ea18cc5b7063118b612285a5076d18a61a2834702ad0236026808c82af055c27a461ba0c6367c844460ba932124a304c973169d181603e80a48c0717f4a2e92488bfb2f8c84484332119044e75381128be709dc1a3828c88cb1c5c3f2414588ca55fca4486c680d706fc38d806b2e9a17cc127976d028917ce35b8ea50d7917c66738ce119c62c046648e73185d0dd611d8375268117b6693843a8bcf46149298261203d17862b294ae8bbb02547ec413b80b6049409d80f90625044e122829103ae044c22345c182e616f40ff84928b7b2ee427545b3a266367c872431986322d5c2358b588aa711dc23a87ab16950236046884a8a1714c43c0878b1c3902f628581c2817302e405e4551a34610e4836453fa566367c8dd453b986a2c1c6798ca7103233d2237c46f15d1053e0a783548a6f2d04afb4445895a4ef43bc95b6849b0ed412641a9a4d210bc84c41a38352068c0dd404b888a012a17dcba716f6332a02dc00d05f5012e87881b71632097c2eb804b0956016a292d0f1036e2c64452825e839b0734bde450b87c2196a27cc7390d2637821e0c09f15a62d0c5b28b2707822c52272c3d909e9137621a883c87230e4483944b5a55a10ac857425184a24f6a255c2830b8616fc96143659b62380c6eb836516d10a6e63f8b9318ca0a6c5db8b8e882b12ac20a84b481fb0b1c17782c901fa114cb7e44d185624f02263c4e108fe1ccc9de96410c0912de2a38545187512d66ce91aa895747146cc91a6893f4bf495f84bd25ed126e59f9037097240ea24cc7dd19c10b4663d82d089134afc867842f25c911ce29685471911110664a852f191110f66728ce12b8a339a21bc64118cd105626184b723850eb62028588872310bc8db428b8516006a18ec7eb15de11cc63842318c4e215a0bfc23102fd09e60a186df075a3ca20bfc13702fe4f12112c1a50ab906de60b92bb22aa12f489c401f803e13cc00f822504f212441c8801f044a09e40a3865d0c6e1aec59181b71a4e42949419035233e170475c4317863a0cbc18b8d6087df0fbc301431d9a9e0c746d743ef8c123084858439187224c521f1d27b097a4a321c8c009000218cca4842c196162c3456f8b0316020b04582422588060892194cdcd1aee3602078c0f1082e05d46bd431b8192410a139c3ef062e0cbc6b64225803e1244004822504e60c6c98a83d31a762c2c33986770c6e172458686a504a90c6e004800129221b642ef8592861b17fca4842b9a62a3cb20c1c16f014f03e415c401f803e13b4053827903050a26604832f16e1060e0c18288859b13741c842a7872a56c402c42898512122c00f4289814e007c3cf822d0cfa192c326974909c20f8c2054255a526429421a9282814f185430880a7003e50bc2e386730f3e181c19383970012000431785930bfe0c32053c611003e50bc2e386730cf21e7c00480010c0e34ec12a860b0c6e18bc2c982b126c20f4c000875b02f6029c58e8afd16162b1c5868af903da0ca212ac673054e11042e4418383061d3a108c0c92071060ea17801f8012000400f8799042209e412a86350c5e159c0c18013072e1f7c0bc868d038e075c2a982cd06de))))) (q (q (q (ReplayFast.packedGroup 6 0x295c0b383ed1e12349c18980a5232623a4038826523fd04d600180f106960d041a7837f06e60e0409a846708164c7452b85e303aa09ba09ac00301e20d2c1a083a707520e041c981f314ae059c140835f06da165c09a41f3800603c41a58341069e0e041bf8373062a13f428581f304dd03c600180f126f2119c9ad80b11e0e4d741bf83a706e60e0418a8db3046608ec52b80a9044e0d0c1b8828d83de178cad5878b112e230cbb88c3b18521ecc3a9422781520c541138189986a33d467b87171982043c0f185310f660622113c50b03de15ec44c88971196230c11397172ee230ea119c393067e0a3413b40f1846603c4233840b075f1bcc18c873d14ad03c6119800306fe0dcc1c0831501e20d0c1d7840b263a1c0c0918a57005e06d405483292c36043c9af81530b650ebe00180f1068608cc1c0837f074e0dcc18a8db30b7a08e452b80a906e2178c153802e86e32fe465a42a78f16350444d88b9150232747b78c24844f0a9c67e95c3198903c6119835900060e041bf83a706e60c546d98789044e102c1b88a5701e20edc26b822a86e30bfcaf94227862a16f4113831504760bfc09080f106bf43840524233800608cc233840b00a605cc18c433195e62e14aaf8b3c825704ac0fd96b915c65da4598423384ee0904001838106fe0e9c1b987890466102c029817309ee08aa119c33f0e660b246d98277069a0e4c2de823f051a005c02e812104660cc428a802b017e188405281b101921762119c2330663181430541f389fa07cc67e8ce51aee33120f9c4fd03e615ec44c88cb1a4e1bac365840e865330a46178c3b1aee30d2017c02f158d0c4e29e849885f70b0c20097a9221e3ff4133915c827b091409e82e685e34534082840085cf111c14842d18b5a2b6a152c2a516c50b0e57d8b01161a35dc583418183024432156cc27170e564461a42a799fa33d42a18c38854b2dfc2978b72853710f4617426584ca13243368b1f209109967fd8b1f0a21014e19f80528457048c2ae802b017e14fa113ca5701e302a4b0f853b0bc60884078802f0151088664f853b085a309210bd06f219e01d485641fb96fe2cac1108b3882572b2c56d8acd04422b72082d249218a032481f40f1854a0cc2060cc39013e2c2a001c00309de03c43c480f1000636cc0958003018209dc08240c18182041400141819ff6032482d41539632053e06483ee8183087402280f10e66000c0a7815309c207ec04894050816119c2be85830b0a085c7d98307030206bc02d80c0842f090418a812317c2186c14d83c105fe06ca0fdc21d008a11fc20595e7093a0c140d980410c06115c0d241b3824602920a9c14f043a0114078800309da138462f8153081611fc2be8585098e00ac091805b1f6606840604153862a0f24068414f800608a47d94145980e2b4c1568b70826338746e682ad170904ae103848d0e3e102c270879301cd03460778c5f1a8a2db409386c902621354442887d0fb6231c2b181530ba23f340688b4e81e3000c078810589da0d6a078c0030f2a18c431c87470e760e1413b821709da3ecc091930b0452181435040bd82524afa046c277068e579a035c2ff1f5d018663d847305a1012e13b83452bcd01265dd866b0c8234842fb8ca0800701240308003011a02f40788043019a038c7a78f070396030c24183ed0e6601ac1bc8bbd1df21a9c04885650aaa041409581072bf6012a082cbdf102601c4afd827680d7038c24184671e9e3c1c0e580c3062a0e1c784814f0056055424a81b3012201ac1b7810526be15ac13b83030a1d01ae0df86f906e21c3c035974b099614e40a290e9104e3fea0d9cf0f28d604143b58370829f038c784838707da120c0e580c3017e053c0488bdf102601c413b836f0c8d053e78380c31e1e51ac3b787630ed60dc4113810504820a9c244821f1b3e04a69508827207103c6071848301e23be40578fd9025104ae28484a70ad613d2094c48f0d2e57b40fd82e30d0503c67848807017e123c8c285e71b3d02f60308003011a02f4a5780b11e9e3c1c0e5816b0ba6010c06685e106be3f8c071846701860c541f684f309d21ccc04887a501e20de4353852302524d24afd8a5704ee14943e54129862a041c24281c3029e1b0c40988a9173e06ca078c3871e121fb4256810700560dbc0a78812817b52bc0578f4f1e0e072c0b585d30e663f6405e83790aba53d205ec0e308ce0c5405293492bf61d5452b82770649023618a80610006059ca9781ad00b60de45de8ef9016a02340fc8f4f1e0e072c131810901c6119c06183ed1b661ccc7ec80911f8e02f412082770be60a343d2830703861c3c078812b0456200c3698128845708ac35687e52eb908aebb68e1882573d5419485390d5604a62ec82c3085e4b9a078c7af2c1e5d8c13286a50e5e237441088cb05ce1bb46cf85f5104e40ea05ec16706b60d4c11d86fb062502367ec94f480070c5403080e30e963c1c1bd83852a5e02343a1873b0c6218e4233812b017a4d24094802b0f5e03c463e8d871b563014168810f0f1a000a078cf5518f61e2c63284cb01e1089e409835305fe3c3a05ec0610c7218c43a5837b0e761d0c1c2952f01c6023409583ed09063f8c0e580c30456089c13b80bd0df60c1c1ab4227aa5e030c7878229044e0d5a115cfe306b6089e37181b38362) (ReplayFast.packedGroup 6 0x1c1358079010204ec3ec813d01221164003826b027a01f4202808104821dd40438581026606ea0a0d17d1b3e48b2099c58108b204f40008f730282138459d87550265050627a85550836050209dc003080a001c04a813b00fa010209dc003080a001c13582410a46001404a97dd0b72188cbbd876b0ec61dbc04383c1062a0a1ca1b81c1027613847b982910082075c1ab81852eee0e1c2588e4d08b6201410d87f52652055c07c82dd028a0d946d68d8d049d055e10690032166137494f413b89ea1554253968281f31d541f7825f21e20be40db403d82c600f467595db01f21a6204ac003010e001418a80950dc605b42768703000e0904135834d068e04ec149812f064615ac2cb80a482770254001816d000e0d1c1a6826b080a13b40028087062a3dcc14980ed825e180a04ac0050e6636cc0018087078205b42028007048209ac09d955d012a0cfc1d4837306fe0e4c17780ed09c254ec370855b03861434020961b232623a42138665086a168482a40ed89ea0294267961b2a8a0c641908777232623a421f83d70cca10d40769080812b0014399955d0276000c0b6800704d60a4c0408079080a021c00083c1012a05f41bc8357072e1cccaae815709c207f40d7857f0a9e12b40d383030de1069eb0d81a718be02920d3c3ef04be10d41c4415786ae18a43f184f4812b0e1c0b68357072e001c1358293080a021c0ab84e1034e48541818301057e0dbc28f8361038602542c381ba834f0e1c37c81b3095a156c1134157872e18a4198830306de070a09dc00302da001c002873302764c3c08f413b82da04ec1bf8122827705b4003826b0102021c000813a817302e4231413b82da0d5c7b9952f02ae04ec0d3876107590b9e6cf843520e5097691b8d9f230d076e05f855d084904be69a8c5f01de014c0978b0e8347048c67580f50345070604082e6827b4dac12e413398be186c0da8113886a123a002c1130006021c0b684ed080a1c0c0038347069a139c002800300ce0c543a58385024606fc09981b5100e154a099c0ef161e2db462f86cd0266521401587d1092a21f42694005862a18e41e081130006021c31880010b3e05b427684050e06001c1208347069a001432c83190e960dec1c2812301e1001637185790732076c002832308c634d40778b0f18be049c18c968109863f22089c1c1027a000c0b68007080a044c03e874b0c05044e0b68007010209ac1c0863902263eca09ec1c107820e04001816d000e101404380010c7204f403e81eb0632107c0b6800704d608ca09ec16d000e09ac31c84f5010204f20f5c16d000e09ac120923123a648ec8c084970fea07ac27a41c18006021c00081c0864701140028f411daa3d0c4008322878b05b40034087810e021400341c18c6218e41c0873b0e861a840e0835487830fcc001433187521e92174c35b06ae09dc183822900fa15e20eacd450d4a014e4b9957a8007014c5e480030662014c2e38f0d080607541bf812d0e16006c7d9839705d21ccc27086250b8e3c34a4084ad0d02100c277827f04da5f7414983150afe06b416d830300823f8c62f815301a206c43b890f083ab1c2c00d840309c209fc2e386251e1a1ccc1b0833f03a90d862708fb3070e06149de86d70ab604b2198c05300060d84001805307020cc438594c686db0b745b2846d1ba90cc602983811792014c27780030c2e09b4029835700021e5431885c70c1a141435086170806048c021874b02260792147c0d3019e3faa140c5351c29036e5638b0d160e2b7c582961f021e036c3c0954283ab0e4c1d481f2825704ac1988b7c80a7075402980030b8e100c1bf82659e1a157409641d5800615840ea423389ea31dc1ab41d580a6000c385827f03aa13a40b3800307e2100c029870b068a1aec11983790002171c3998f0d05920d7411bc3192c3508ce3d28387072a07ca113c02b18bd07ce399874905b5075600183f100a61c2c3d285c709ea0d6c136860d06ae055c1cb86df0a023ca2029c381000615841c2837b00a6000c38585c727b65af41aa85df072e15e2029c00304da000431885c70c2e183428287470e86075402986a083cb01f43014053868a048c021811300fa196c02980a483ab000c30b87430e961d1c000860d0b4e0c54201872d01e20c640b983f103aa4d7c0158c5f0aa50756052807d18be118c25181db056103c6b0d842507560182029c40709e9000e00180f100a612349bc419394ae0bfc1af414b83ca052a029c00301e20dfc1c0837300a61ac41a0834302461aec0ea8a571a4e064c2708227087605242a581f2844f2c3456f8e8b1601064e52b8d270d76148c270813502920794b5782f719c632fc673810f03261e146724149986e30e46178b87029230c209acac7161a10045858adf026a2bea0f9d6af19cd07561a0812306860bfc05291930362099c69381d52a760fb40f980c90a5107ce58680711d162b7a0eac57d08161384394413583c61df40c940fd9f5e0bbc147880e80a709dc07e840b09c21b7402940fd867e1ccc3c482c9067e1e8ca5b96b30482048c0529193036223a42be83ed0eee03f406484ff0bb2367c26184c520bd03f62008621104e365c87640f180060e4c1c0837307520e9c1bf80f1069e0d041a5813501864d749ad93791e0e03f405780b5046e295c27e87891fb2)) (q (ReplayFast.packedGroup 6 0x5c44498098849f3d345678b4d2e5a2d3a0abc3970cf619d41f686b8820b04141278156861340c4942927f25324c442b4430582f6026a17dc3b704d90b46091800705f60b42179cb2518ed0a6e3d08393099a536c20582f30c9e0f7c26b823b0056295c14d42bb8c2a09dc2668b6f04e2102c2c984d70d324c2c5af849c824b0874022822f060a0aea07ac1252bb603d20dbc05b2bb60402017c02f013e30ba0a9c1b70eaa054c58c826708e10c1e0db875502a62c6413382c285031e64308867d0816193414041858c1e13340c24303818a1e6430b834700da183c266803d04d90be62e382db012a0e6409c8f3885d318d431786110b3e1ad216ec55123750a5e14b84b485970a4404142bfac220594152c40b0952007a149d2cb207e46ec23e92f08107020c20a42918a7214b42a28e148107068c24f847d2542020c96a408d8a82023201bce29006d01ee32b807a8507189427c42818eea1d7212fc3950b5d086625887e8833f1e74362417184320c2202bc05704be3a2c0cf4119823205c42204029a51e40fc97992f1259643148dd80290dce170c9dd40578766015c30942718c1a102c2f5827684db0dd413b40b987ba02e204cc5ff0131097e3f5831d08f61fac237831c84230844856405788f6015a122c3f3048905260a48ade849f034c0678fec81eb03d426f424587e209ea11bd30d2505026604c830e846b329466f8ce319a60df4664423184621124206413f8b4a1b6409f422788960f8c9494221a192110c96e420daf6a09d2101c74f288a4c4a0fec42908ee5ec20edd227210e10e491141c18e9a0cd41e58c38837b1ba459141bb8a7609bc2f184370441023e9ec808f048906ce00381b88093012466641af89260c6410a41a787fa0ffc13d41a3893641120b1d0b5219e41bc23e8fec82a34524215905e81df351419a80ee824f1014ac6408d8a960a0202ec2c9072e0c0c176403f80ba13b401f406b9d1e456a01fc0bb00ba00fc07683f7011a01ac39984a10b9a502c007812706f20542093c38703b651dc03084b3024d023625085cd0632025423083eb07d202341d7406b807e02ec02e85cd0c76189439984a1281e15742aa800f1ece139c9de403f80ba13b439d837b00ba1e4407680bb0b9a058c18c8173030a04e437980a500d6502c01f83fd14ad06161a3861707fe09dca0583e12d35058e0b180bb00ba0fdc3a5837b070a03b40da85cd281600347ec817302720d1c07841638e761d2c1bd838501da058c05293490a320184886918505c649520b1c0bb00ba0fdc0b1831908c204e41a3861707fe0f9c01b827682c702ec02e83f70e761d2c1c280ed0b9a0c54a05803f02c604143ac82f106a2108a0b1c06128b214643e2961a8277115461a8c37037a30aa068c1b106be464c34e961a80bb02ec1fe80d0809709b4135834508c2012c01bc45d08be0174ba04033a48e10ac84a4031806600c401b906c80674394019905681a303b405d85cd281600fc068813b02c60e5c27781850272068c52b81a70c761e9417683030149069e05d85cd0de604e40768001062a18c41c2837b0e9602441c5853b26921f0c0a241a385fe02920c2c0ed01761734a05803f0276058c277814701a2061452b94370de6124c0da818b970201cc35592f5208643248df85bf1d71061607680bb0b9a502c01f84ef05fe0d7c2e086f32c35058e0688354827703441ad412782764bac260914c81a302ec2e6940b007e003c00580ed04ee058c068834509d20e1425097dd0c7636cc3998625047e4ef49988f67033613bc2aa40d182c602ec2e6940b007e09dc10e804501da0c541ab82ff04520c1c1c2863b05da1e9405281d50362464c09390ed07ee138406885db0f6d058e05d85cd281600fc13b800f001603b40b18345030a18ec6d98733047e0b2c29981d10e4a0e1a0c2c5cd281600fc13b821d008a002c0c29741047e17a42bc41858b9a502c00783f70e860dec3a5817304060b1c11b416381761734a05803f04ee087402280ed062a0d5c9858229060e058c31d82ed0ef61e9427080a51a8a03bc0ea8b6d024e2edc7544163a616087402280bb0b9a502c01f80ed05d202920abd01f019642420a2d24f221a130492a413da0924b548e285db25f904ee8a892ef09764bca099c3bb0a3608d40c540fb81f6494a097d007025e11c408284b906364322097d03d23724b2423e92ec80a7317c02980ef0c5634d2063c0c7054903ee80f918508fa48f2076d6110177000c00282710789025600087331e1a0d7418c409181760d5203ec4ab050646ac2dd91a8800b001404a86232ef6000c1e280ed012a02441a6807d01f6001419f873306e60b2405240fb81220dfca9740ed80060f14002809501220cfc1b987330592000c135813d06fe1014143952f0736010422d961b2326201433286948123000c0b68005000603ec0488087062a001c202812f09da0d1c076412f8006001c07d809500fa0244202860281f7000c0b680950122000c003826b027a10140964091800a0254311977b0e661dd43b58003010e0c5409984ed02da101427380070aba15547bb826b068e04ec048812f01f611640d181b501ee154a07dc5210f0e03ec41b413b8c465dec399876b010e19641bc81c1027a0c64164852101f6586a099c00302da001404a86232ef61ccc00180870002) (q (ReplayFast.packedGroup 6 0xa4a019c033008718dc35d403380020044174802f000e06e431b803300331d3c1e98adf161a2c2c00c8afc806700440178007037250bca6d864d0c9e0fe41529611042900be0038637002200bc019821d07ee007a019c04503b100be000801105d2122c33a867b000e06e431786370c6a1974017800700220fdc00f821d008a122c33a867b0c5e18dc31a800106e639b413781e1038e07240198121014e0c2c14a40338916119c05483f7003e08741f684810cea19ec021803306160c3c350884f056e4d24387939f0f7e04cc29187e10f9a33f46768c3b0e9a3c82019c025055a043c172402f8ce21ecc0df80070aba0fdc1f68309064e1654350870f0f990046036803300220dfc017807b007d00be008802f03ee0dfc01985c700da000431784ef0c0e19e430886770ce60d541cb81370d42065c118855507fa04b2008c03300da004403d805c802300cc03680010c5e046400080330c0e164c33986770cf200bc31785c700da059c3088607000200441c383cf06a9004620483fd09de1574308839306e60d0400882470056017c310403380da00cc1bf807501231e2401f407580ea01b41b0802e80eb00bc0b38075005e01b4019837f09e618bc31a837906aa13bc274816d01220f9c06885231c16066c0638e5700be0bfc52b83f9017d03461aa831501a203ac17f936114ae11340768d271a56408a076c4771be103ae1af805f089903461aa83152c360bfc52b844d017f349c0324091862a000420587290b6e024452b9349017e03e418240bf82a60c9203ac02f02ce000431a862f00da00cc1bf802f09e60d542ff867b072e19d40e18467026e13bc1bc831509d205b41fb815700ea382c05f841d060d01d60218f77044a0a0c083844702a605ec052406d8c6e01b2019c0330f1200cc017803f07520d041a78393017617343998db30d0a18ea019c02f06c200bc279803309de059c274816d00ea157418a838706aa1fb4046810503261132067c4b7020901d62ae83730682536c326864f0bca295c1fc80f0806719d433d802f09de18bc31a800100660e1c1aa85ff0d42077c9b1872106de0a640b3816d0ab20fdc1be9335005500ce0178167005e0d040b6867b0cea0e4c1b982ef09de3c241af84fd1a4e55f4035402f806601b4017807500f71c04a0a4075805e00cc036805d807e0e4c145402f806601b402e8703005e1734019863b0c4a5f7401f83930ad5017601785cd006618ec03d800706b603b4399837307521a0402e80d1014901b61c08747007d00ce01785cd0c5e00cc308879900da0dfc1bc807b099a19f433f864d0c965844a05800b2e8e08ec276800714ae0fe41a983970dc6001c18a8b95064a1c0c1f3961b022a0c049a49109034a04ba036c0330c2200bc03d84ed000e173431784cd0cfe1e6433e864b2816002c11d8a572c22193431b855d07f2009c1784033805e01d41fe803306b65bb41ad87a106b200bc2e680012816002c1fb94db00da193c1f382f309e901ee1fb802e80eb0dfc1ad4033805e148c00085cd06b218dc003940b0aba002c006848b06ea18742d2864d0c9e5d2411d8a572db64e8409a8d2700ca00cc06980cf1fdd019682190c90192493202fc0a501d6586a017c007017618bc02f86110f3201d403d802f06fe0d4c1cb837900ea02ec003805f09da000431a862f0b3e1e6430886e30c6e0c5423386750902076414284e707da055c032810900b6068426884210a360b2c31e8f551b0e37dc6e981951bfd019631b865d000e3f8c05f830702aa2f8415884ad0a2601942c588b1021a087a05fc35f064900be03a80bb00be1e64308862f000e00bc03dc67d0c9a1a4400a8421025900be03a80bb000e017c27680010c6a18bc2cf87990c221b8c31b84670cea39a427383ed005e0e1c1a9818703be1fb407d85a500f612b4165817a805f048c003831507260dcc1a182ef005e201c0aa806504220b0a017c6e3000e02fc0b1835f005d01d605d800700be13b400086350c5e167c3cc86110c6e0c542918f730aba3ddc1bf837903560d4c14084670cea39a4142828302ae054c1af87ca80bf02ec31786370c6a001c00086bb06b20d6c1cb85ff06fe1e841d3812300be181c33c867303e2164c0cb8011048e156c015858905ee02fc082865116d22d9cbb48aea80bf0d6c1bf8123074e0dcc1ac8397017618bc31b805f2dda02ec31b862f06b60d641cb837f06e60e9c091805f000e1aec18a84f50536000405d835b0f4218d431783590cea12042338637072e0dfc1b983a70246017c2ff86bb000e0c540ab84f507da09e42ee835f05a2349c47482111b3e0e4202fc6bb000e148c2ae848b19521384205831b0952017c0c78a57076a04d469381cd008203e4173828e80e323a40529193036201c403a85b086fb02fc0bd85e701350dd6245879f0c6a164c303806c86cb09ec13a807907c208fa1b0c4f30d7509b6135974126a209b21aecad7169234345bf41198b961c04a1186770ce61a242e486a107260d52046c08d02310d461f0859283eb2be45808b0715fa2c3458583d50d9607d476b42ad855a30e2108c4b717c210ec0c084c904210b3e59b8b6316860b3c5b44187817e55f40c3433196ee2d345c28b3d032a2d6a18ec42f258d0c6e2058b2f29b50a86b2382a105e90c261849226861f19ec33a84810d42) (ReplayFast.packedGroup 6 0x1c40a7861e801b004430a8001003e2dbc0068081005e06dc31a8081281609ac30a8b6f0d76197412083f309c2022c119837f29b615745ee8be1004500be008800d003e1aec30a86350102502c13584cd16de09041f984f50116187401e864d17ba01040da8c5101ee044c30d400d8086004430a8277043a011400f84cd0d7618d400084e105765844a0583e70016003401787a1067e536c327839e805f09dc35d83150cba09040008357261608bc7948593094a15542068e47008e0de4017805f018d00be7f186bb020a0b3c01786af0c3d011e35d818705e20414ab984012f520542021c011003e1aec3178635000213d430a8277099a2dbc30e80510c9a09b4a02833f05fe102c2c7940b04320034007838708425204257401f880a004430a8277043a011433a867b0916119c35d862f0c6a1974120800107da13d4092856d06ae165c1bf83730246007a01cc727031a0f8412f4033ac3623a46cf843509fd00be082824f16e62dfc388835c804700e412e861b028207ac21a917b0b7e056410d401f9fc6464c052812b03621ddc06484ff111e16fc0ac40198bba108400e80548023004400c801f070a18dc1c087470c621d0c39d802309da13cc09180350272009e0b981ae8047171c000808f2d7a094409c86a10571007e00c80110002007c20183f104fe1bdc38284ed05b60e4c17c401f880610241fe85c70c5e181c33b8673003e0ef41e38171288e075c27840198032001c011874709de1cec3a1802700220594202803304a60f840174023804600640038027002213bc0b283611b6600bc019c6f3042900be129948b02e60c640da82572b81008e2028019804e004400081b90032051c0178023070a1d1c31886390e8613bc3798567006617040c5924d2496423491286e7018100ce37981390a760bf43e1804880470064279802f003200440138033028e06e427783610046010c0bb834902e65a241978139204642540658afc8087062c693924c806700bc00c80110372009c00884ef06c20fdc23385c1092604e43a880351a4e1a5c04d854502c2056c7a18627049a4952017c019002206e4013837f07020dcca17820126fe1dec137802f07620d842f18d2700ca088c23d8cc119ee052c61a402f80320ec400883810372009c340837f002250bc1c08373076209bc2338f090652349c21d83130932152467b402387a62c34583873508990066017802300320de41c2837f0022009c3c481b909da1bcc16183d301ca00cc6ca8104806706b410a402f804600641c2837f0022009c399878908ce1b8c0dc83f707da139c276849302e604e401a8751013606b49e085450105008e00c8379070a0dfc00881b90e9e00cc1e98011037200641bf838506f2009c3998681005e11fc340874f00220fdc2be81db004601cc693811501aa44b4313805b084100be3a7849302e604e401a922b22f23f1c0a64019802206e4000802f00320e043a386310c721d0c2b3874f07a62b7c5638b0b15fa0f0cb908b0309c22c1a00cc047070e006401780110372009c27384ed0be215743f6804301b5011e00c801103720044a178373004e1bcc05487890f3a50bc27d80470b9e08f403a4019805e00440dc8019005e00440dc802706e650bc37980a900ba0f4c0e08188805f00440dc8027000200bc3a386310c721d0c2b383810e9e0dec3a5874700220fdc031847f09c2048c06a82b50a6e2e04039934902921aac2a3806a80c7124c0b9813903b500be00880270372018c03b86e307da00ba03bc46706e650bc054849302e61e2403ac04706e2178c153826e80c7009c00881b900c60fdc3a78387002201d42be847f09c21fb4afb80d480eb1d3c233820b00ba2e5409d86710b7a027ca88853a80c700440dc802706e650bc23380a90bc6119c249818902e60a340dd83351a2500be27685f11e12082c01740438aba033a017c5bd096e04e407d40278c6e00bc0038361004e00bc00384ef0c5e18dc31a801100020ba420280430002001c03f807703ee0de41bf801109d20ffc0b285f90a46018c398934908620fec10a8477161a2c2c57e80d91605018e35f93151e9a13f2021c02f0022094c3b68243000218d431b862f004e0dfc1bc82e9080a1334003807f00ee05f40fb84ef07fe059420885f90aaa010c39893491ece17740b9806306560ccc01a8b4d053a3482031ce050569010e98a95d502e602dc116402f8c6e00bc1b0802f0d3600440dc802706fe18bc31b8635008613b403186b30d121a3433f813f0472004c00f83f707a62c345638413160d00be00080110c6a18dc317802706fe0de40dc82e9005e13bc0fb807500f60c340b7817f057d01ee98a83d303e901d6233867b0cea1c541cb81830e6100be000801105d206e4013837906fe18dc3a7802f07a600ce5868afb158e2c2c57e86a50e261f92017c48b08ce009c1bf800100220ba40dc83790c6e0fb438a884f09e9009e013802f002200cc31b8491070e13bc1ca84e907fe05a40ae855d0fda08c4096402f8022009c279863709220e1c27781b90d7600ba019c6370022009c2488387072a0764202803280bb1a1c5864033802206e431b802709220e1c277800105d200be274855d0fda02342f682c0804f18bc31b86350022001c0dc802f099a00cc371879909da19fc33e855d054a19341f383f9004e)))) (q (q (ReplayFast.packedGroup 6 0x72c8f8808500220fdca8c83e707fa0fdc017800509d213bc04281ff028e002407080af06c621dca1485990b3616743f9842127822c8c050820f0aae01840144011805e47c400884f307021aec277855d06e6001404280c326f2119c20183ed03720ca4693859120924b5497e88272389004604280e300620fb42018467010a07fc5dc802f000a13cc27780090186037c0dc836302120064409829f115200440f480230aea225444b886510aa230c0ce96d9085e007c5ce837b2d3e1e3cb398cfc806313bc3a5855c805f0214013d421001202ea002c08501c6049c1fb840300120012011c0bd234d007e4158cc280371224bbf80f28033037c2ee94f4802f157c9a34011853e1504454400f99aa01a4679400b888a14da001c625059a0bb2000c001002200343a386310c721d0c03680030c2e159a001c00d00da00440d38003001a01b43a583810016003c277820306d1003e008800d00da002ca2280030e960e041b4820304e652a404481050a720c5a005c00d00021d0c39d801100da08341f085a7000618e43a58631025a079410e804507c21a84158823f0a6e002c00b80b88007003431b8002801b004400781a7002200341a6800f003202442e686170f32061200cc3f7001f00440068617001e172c00c80bb2ef65f7413a8625043a01141094019801a13cc008800d0f3203a400080c50c5e003c2e5869b0c2e090400d827b04ea13b403c8081080a087430784cd015a011434583650d1a13c413480991c42073c02d8059012e1474291801f00460bd4196801908ee11b45fd401987060062011c38d0046439200fc01f05ea3d3405582a10031007e946927b089612fc892401b801a1c0c007401986ba5fcc5bf400f8022003430b8241001e02ec6d9827b04ea13ec2e7812709e6139c27680790102006400f801b0dfe014c11f8761006a016c771873e80371ccc05d8173063211146c98227045608841bc801a803f173caca879d03924cc437f4019801a003c05d84f31ee600d4006800f017613b42ae837f09e63dcc0138052801f004400686170dc609040008635018a1e6417484e709e613b4074834700320c8c0078d050c96010407f85dd0b6a0894301400f8022003430b82410dc60064191800105d20d1c2798799018a19d420283ed038609dc2cb800f01f61d9421c819080330044006800105d20d1c3cc80e909da185c3178635033e13cc27380c50cba1b8c120801f0c1e3414181802f0eea09b41f9801900fa04b402c87ed075600cc0aa858b11621ff401882a111d21ddc1908433086a037483e40318062086c16e401980fa16047bb801908b6201410d87f70f5a162c14b8824803f0044006800105d20d1c3cc80e909da185c27984e7018a197403e86e3048219d420283ed04ee087402281c30b2e003c00f812309a2016c0d08fd90a36087c728821b0fee1eb42c580f309120a446cf401f8cba01f47f191930eee187c0d880c908fa13fa007cf73003d0036007800d0d01008e16991908037085416f82d51f8e4642007c0230022069c007800d0036180c020836b04f602247b980348037006c0088023048a069c007800d007a00dc12a8039011213bc13d85c7012900de0ea803702e60db201ec01b0022008c106821d008a069c007800d007a022427784e904f61e942e381f31e1a51140ea8220807b00440d380392b823dcc1b44039840603ba01bc6ad0d5604c200dc011001a003c01181a7285e006c044837f04f6171c132401b804650bc1b9837f00220834122800f001a13d4427803702e6028c3138db30036398a01bc123035d008e00680110d7600fc1a5800d01760ff400883ff04ee087402283e70942003c01f837f06e60cfc1d383a9006e03f401c8123004500e62708c990b461532011c55d00ae586a007c00d00070044202812707ee000a006c0110c2a003c5b7800d04f60204044824500463dcc09180f529ba13d2011c0110c5e003400786bb0046069c30a803906f200f430e879f1c9a19345ee8c51008100f635d8245034e18545b7827b011213d442793132b820ad45ee867d00860da401e85548087022498984f50d760204000858d02020f4431086c1054100f6283822c80730044317800d001e1aec01181a70c2a13345b7827b011201e413a863500020e1c01c861d06ea014427082192612163a01cc6bb007215741b440238002008c30a827b06fe047c30a84cd1cda1e84a6d81c70c9e13c41b2403983fa0e82011c61529b62f7401a400f8022049c006c023001a13bc008834501120d2c35d86150c6a1974120816702d6057c2748fe3005e502c1f3800f007200f41bc8e0b03360b1c02f861f2c360294063813d1cae1aa4198403d84ee0874022834b0d760c541c387ed04620234257804b020a190c21281452ae61aac09e4039801e3f8c1a2834b028e1aec18a82410a4615741bc82c7007210fc8c98777036221d47ae4039801e0b1cb0d805f2ae60bd47a681fa805f09c417d840a80470034274848100221854006808904ee501433a867b043a0114277834506961aec18a824102ce05ac0af83f7003e008c1bc8e0b05de107401580708047087402286bb070e00e420e8231011a00aca7a82170c86032421d818105c6402200fc6750cf60874022865d00023c241bc82ef003e0a0c1588350803f01f47f181b1014a) (q (ReplayFast.packedGroup 6 0x7e029801f05be008a00cc0d700ad004602380050012148cb1684ed005a15146718bab1992004419e81ed0066021c00c8cd2805b58b4002800919f613841fa806f00bd00860e88020800716ac001402385aa0b8486d401f807600b41698052800f01cc5d9801f19ca0454038837f000d007e1c08007803e33d4667802319f2016c5c082a3000a081c65580071771016e667801f19ea008c03b84ef176607b467c8cfd00b601d46724077999e0e1461c81e700b6008c67c878d074621143f38077161617ec2a38ce480ef007c67a8385187200142468bb319ca02740888547101a33c203ac5450eae2d1a02dc01f19ea008c67c847908d62c2c02d8cd880e7007c2778cf4803f01dc67c847500ea30e40398cfd003e557c662407780ea30e400f8cc502ea01cc67e878100122b24585401f80ea007a039c37b198a01d461c81750ae201dc0148cf900f22c2c00284750a8201cc20b40798ae201dc0148075159230e203bc381199e1e3c0048b0b00ea30e41bd8ad5198901d603a838519fa01dc1bc8cc480ef35dc672407580ea11dc5854075801211d467c401f86f630e46728d270d76045c00f803a80e72ecc0878c38803f007c00040559e9e05e2026c71f1e150076091801c808f365467b854519c10106002804500da0c44164802500a900760239125003a0fdc88f401d808e4494201912b220601dc0208ff520a2011c89280730192099c21791230c4e2dac00e86ef009a01d200ec047224a01cc1df801d0b1901de82880411fea011c892865d22060324133856900eb0fb48904073a0a244a421c911f00e6011e03a911f07fa440c03a911f08ce011a03ac43520a1011e02383ff1fe9011e89591250cca0f9c890804721b901ce1fb912480e31aec6938123007501a619c8bb506763342021cb230085015694d919b05b2496a01ec4d900c100464098073050e0042017c00100e200460b9803d000a001c0048707002200f4002800700aa00bc38380b31df2002403a806900ee16a463f4077805e015400280b3007a001c77c870700ea0cdc154841880d30cdc0048dfb1ba60aa40344075980a16a45c9402f807a01546528075005e338203ac0b3000a001c77c8c2f175607b40048ce30f1a11d42a08e9f1142211cabb403d810e00f430b8044807b001402a839b007a01c4a518077043a08a403a8005001213d41bb80111ea901d603a8c04804f021c01340779e1e01c203acd5d077237f2038c07100ee01541cd800900ea00145df81ed1a5e0cb4bbc8845113a11d4a7384e318860e14b07407580e201d403bc4ed1a5901d60048d2f03320152038c005177e0154698833b001234bc03895991a5901c60438bc880ab00145b8807100ea01546988335010e01dc69980270d4a50bcb358d2c80ef021c0138bc680ab01c41bf807500e208149c18d0300ea310c03a800516e2043c0f1807107020dcc69980551a1d01d603880b3040a021c06f4071800a346403881dd18ca048c2658005007a00246d68b71010e01d4a5197651b5501d6002803d19920d6c7fa910304b24372038c4ed00e2119c0048dad1b561e2c0028b7103de02cc0438483177a366c63285410c7e3a7c44b889b10aa22e44798d7926620dec3298db1079a199c34d85ef193202ec2e74071810e4dc2037c0870e0d014e34f805300760b5c016405385b2024a00ec0530039000e029800280db014c1d2406b80a60892033c0530411019602982bc80c7014c131406180a6070a02fc39d063d00be103802e80bb119c018405b810e006202cc5770b9d015e17b8117170d014e02980008043074c0e28020801b123400640558a96533a008c01108ea0b12017c48d005d014e04381ca80a3188c32d403b80a2454401d915d21da0004061808700a63ff2028c055227610d482f403b80aa44ec876803b0b8a443c028821b0ff61eec2048ffd08064544069806f009a0fc48a04051a1da443c12c825b00a1014e413805280ab01541ff8ffc80ab0fdc03380e30001014e1f6914080a33ff4204915c803b189c2838dd1089e007425982eb0b3a1d0433d8f0c80974d1c0b88c6a8093012411b929a8093012494a84bd24fd012698684b924f900be059802e8087010c802919d232e1bd48b14043855e367c81488ed23bd003e002800900860bf42ca800e808700140048043174d0116013827a808733346658cc703de0aaa016d19500864774024926f008a49d412485d70082409c0169221107e38d2024d22121320fdc930804b213206a421c927300864774313874b101249d49038b1f0091012e0648049880a409a021c04301860002021d1952442011493a825b0086498424b87f91036012c0209027104e4994254828705661994024404b80960104813404b808a019c13d8027000101261f6926e8087010c1ff9026808746540229275104e010a022d2210812409c022919504b2171420183f124de49940699354808f16fc130810a808b0ff4930404387ce4992020c087000100fe63584a9109d00f6144871d0f0500e60de820e806f021c2b04035848206ca019c63f08d62e3a018c005292e001c071402f800a001c073402980521e2cb0e402999e61e1467a40238012000200fc0050245006610380b5090e039a002c085000a009c3914005800a046c08e8005001218042f040119baa11a46fd4005810a) (ReplayFast.packedGroup 4 0x6fc2ae8187000e00b403485950d46136a00ac0270062004c2738037010e0fb4246827b004600240058db300a2005411c81432f9a005c36f80190f4a00849b1804c80330dcc01f4015804e004c2738037010e09ec0028b2318d600541bf8019004a007200ac031091a002c01b8087004e0fb4009827b1646011c6358009004636cc02884e7099e0014061832700861e940168f09002a06b42c640158fde00f2009c0270062123401b808704f6166c011800900161ccc0668db3000a00ac01d823909ea13ec6a480430026012478481f9002a4f0400fc4b1003d00567bb80051ee216346068421002a0192024c4450091004e002801280870014061824b008500ee013800528d6016427a402b8076009c018848d006e021c13d80230012002c6d980051e0e00d47a7805309ea173c027946b096208ec00a80b100c63f640358121014200ac11a4053840a1864036404d8476018c1c3403b804e00c42468087000a015427a4033840e0132011c0870045002e043800b0047120c071400b810e038c013874b0c620e0431c803700120fdc01987910e1a173c6f584fb0da21b3c033800b0046149ca7a40338066009c0028381024e1d3a019c02707ee1d2c3188005070a0dec06a84210a6e09f49a4801e805b4a6481892852d4e49fa011d5e30b4d))) (q (ReplayFast.packedGroup 3 0x240058023002a004cbee946b000a005c01a80070052003c00888a9020615cc7be874f06ce334200bc46700710056004800b00263c340138037010e00146a48d5b06e60dfc022803500ba02a400383350aba0352001c00b0012004cbee946b0c76189478687331b66009c01b808709c2139c001820506e60dfc7978f0729661d847a78559011a0102001c4e7001200dc043802704f6138400580132fba51ac6d9801504722c8c267863b0c4a3c3400280c30f4a0c9c0308011000613647b8802c802b138402584e70f49004e0058027006e021c00280c304f600c424683ed0026133c2738015050e18645de802f006a) (q (ReplayFast.packedGroup 2 0x8c001800d002618ec3128f0d004e00c40028f091ee206b400f40058012021c01b80270046002c00997dd28d609ec6d98003001a00540038005006a011c783803107da1b8c31d86251e1a1ccc06680c3071e11140b1821f003608d40d18827063a04a2006c037010e0034019840a800f00dc043802704f6) (ReplayFast.packedGroup 0 0x800300121d1c3c44003810e508400580091b66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36981 : (runProg 6 (evenMask 217) (s36981,get4 s36981 0) p36981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h38 h86 h88 h90 h94 h100 h102 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u94 (R u86 Z1111 86) 94) 118)
  have u82 := (R u118 (R u94 (R u86 Z1120 86) 94) 118)
  have u70 := (R u118 (R u94 (R u86 Z1122 86) 94) 118)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R (R Z6750 u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z790 79),Z4364,(R (R Z7404 u85 85) u88 88),(R u79 Z790 79)⟩,⟨(R u100 Z1860 100),(R Z5036 u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2672 u36 36),(R Z5850 u106 106),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u100 Z183 100),Z3719,(R Z6931 u70 70),(R u100 Z183 100)⟩,⟨(R Z1045 u22 22),(R Z4650 u106 106),Z7649,(R Z1045 u22 22)⟩,⟨(R u100 Z2062 100),(R Z5176 u106 106),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u49 Z2921 49),(R Z6068 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3970,(R Z7082 u88 88),(R u65 Z449 65)⟩,⟨Z1370,(R Z4777 u106 106),Z1370,Z1370⟩,⟨Z2317,Z5432,Z2317,Z2317⟩,⟨Z3112,(R Z6222 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z647 79),Z4140,(R (R Z7208 u82 82) u88 88),(R u79 Z647 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z4901,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u108 Z2493 108),Z5661,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3267 63),Z6539,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R Z6803 u88 88),(R u65 Z31 65)⟩,⟨Z935,Z4464,(R Z7500 u88 88),Z935⟩,⟨(R Z1920 u102 102),Z5055,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),Z5883,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3764,(R Z6978 u70 70),(R Z268 u22 22)⟩,⟨Z1190,Z4694,Z7737,Z1190⟩,⟨Z2108,Z5211,Z2108,Z2108⟩,⟨Z2971,(R Z6114 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R Z507 u106 106),Z4020,Z7109,(R Z507 u106 106)⟩,⟨Z1400,Z4826,Z1400,Z1400⟩,⟨Z2347,Z5462,Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z6292,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4178,(R Z7249 u82 82),(R u94 Z703 94)⟩,⟨(R Z1629 u30 30),Z4922,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2529 113),Z5729,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),Z6574,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,Z6866,(R u65 Z70 65)⟩,⟨Z970,Z4512,(R Z7540 u88 88),Z970⟩,⟨Z1978,Z5094,Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R Z5975 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3842,(R Z7015 u70 70),Z349⟩,⟨Z1274,Z4730,Z7765,Z1274⟩,⟨Z2146,Z5254,Z2146,Z2146⟩,⟨(R (R Z3017 u90 90) u106 106),Z6155,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4052,Z7144,(R u79 Z556 79)⟩,⟨Z1426,Z4851,Z1426,Z1426⟩,⟨(R u38 Z2363 38),Z5504,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u118 Z3217 118),(R Z6390 u88 88),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4228 u106 106),(R Z7279 u82 82),(R u15 Z737 15)⟩,⟨(R u38 Z1729 38),Z4961,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2549 49),Z5746,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,Z6628,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R (R Z6901 u70 70) u82 82),(R u65 Z128 65)⟩,⟨Z986,Z4548,Z7596,Z986⟩,⟨Z2027,Z5137,Z2027,Z2027⟩,⟨Z2876,Z6028,Z2876,Z2876⟩⟩,⟨⟨(R Z401 u70 70),Z3878,(R Z7044 u82 82),(R Z401 u70 70)⟩,⟨(R u26 Z1304 26),Z4753,Z7805,(R u26 Z1304 26)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5294 u106 106),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3068,(R Z6194 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z604 108),Z4104,(R Z7175 u82 82),(R u108 Z604 108)⟩,⟨Z1465,(R Z4884 u106 106),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5636 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z6454,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z758,Z4324,Z7334,Z758⟩,⟨Z1808,Z4998,Z1808,Z1808⟩,⟨(R u113 Z2624 113),Z5828,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,Z6708,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R Z6760 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z794 79),Z4426,(R Z7424 u85 85),(R u79 Z794 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5040 u106 106),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2680,Z5857,Z2680,Z2680⟩⟩,⟨⟨(R u100 Z187 100),Z3735,(R (R Z6949 u70 70) u88 88),(R u100 Z187 100)⟩,⟨Z1130,(R Z4660 u106 106),Z7660,Z1130⟩,⟨Z2066,Z5183,Z2066,Z2066⟩,⟨(R u113 Z2943 113),(R Z6079 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,Z3980,(R Z7088 u88 88),Z459⟩,⟨Z1382,Z4781,Z1382,Z1382⟩,⟨Z2327,Z5441,Z2327,Z2327⟩,⟨(R u108 Z3116 108),Z6242,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4148,(R (R Z7214 u82 82) u88 88),(R u79 Z658 79)⟩,⟨Z1553,Z4906,Z1553,Z1553⟩,⟨Z2504,(R Z5690 u106 106),Z2504,Z2504⟩,⟨(R u63 Z3271 63),Z6547,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z6819,(R u1 Z36 1)⟩,⟨Z948,Z4482,(R Z7509 u88 88),Z948⟩,⟨(R u38 Z1926 38),Z5061,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2738 113),Z5907,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3774,(R Z6994 u70 70),(R u15 Z315 15)⟩,⟨Z1200,Z4704,Z7742,Z1200⟩,⟨Z2125,Z5219,Z2125,Z2125⟩,⟨(R u26 Z2980 26),Z6130,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4028,Z7114,(R (R Z511 u90 90) u106 106)⟩,⟨Z1404,Z4832,Z1404,Z1404⟩,⟨Z2351,Z5486,Z2351,Z2351⟩,⟨Z3175,(R Z6350 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z710,Z4186,(R Z7254 u82 82),Z710⟩,⟨(R u94 Z1645 94),Z4929,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2533 113),(R Z5733 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z6588,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,Z6880,(R u1 Z90 1)⟩,⟨Z974,(R Z4528 u106 106),(R Z7548 u88 88),Z974⟩,⟨Z2001,Z5099,Z2001,Z2001⟩,⟨(R u127 Z2834 127),Z5990,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z365,Z3859,(R Z7021 u70 70),Z365⟩,⟨(R Z1283 u90 90),Z4736,Z7776,(R Z1283 u90 90)⟩,⟨Z2156,(R Z5261 u106 106),Z2156,Z2156⟩,⟨(R u63 Z3024 63),Z6166,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z567,Z4064,Z7151,Z567⟩,⟨Z1430,Z4855,Z1430,Z1430⟩,⟨Z2367,Z5508,Z2367,Z2367⟩,⟨(R u94 Z3222 94),Z6411,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4236,(R (R Z7293 u85 85) u88 88),(R u79 Z744 79)⟩,⟨Z1765,Z4965,Z1765,Z1765⟩,⟨(R u113 Z2569 113),Z5750,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,Z6650,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z146,Z3683,(R (R Z6907 u70 70) u82 82),Z146⟩,⟨Z990,(R Z4624 u106 106),Z7611,Z990⟩,⟨(R u38 Z2032 38),Z5145,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z2881 u54 54),(R (R Z6034 u70 70) u82 82),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3882,(R Z7049 u82 82),(R (R Z405 u70 70) u88 88)⟩,⟨Z1341,Z4760,Z7816,Z1341⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5299,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3092 u44 44),(R Z6199 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),Z4112,(R Z7181 u82 82),(R u108 Z609 108)⟩,⟨(R Z1470 u30 30),(R Z4888 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5641,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z6460,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4340,Z7354,(R u15 Z762 15)⟩,⟨(R u100 Z1847 100),Z5004,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2635 113),Z5836,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R Z6719 u70 70),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,Z6766,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4444 u106 106),(R Z7464 u85 85),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1874 38),Z5045,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u100 Z2690 100),Z5863,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3741,(R (R Z6955 u70 70) u88 88),(R u1 Z212 1)⟩,⟨(R (R Z1176 u85 85) u88 88),(R Z4672 u106 106),Z7670,(R (R Z1176 u85 85) u88 88)⟩,⟨Z2076,Z5187,Z2076,Z2076⟩,⟨(R u113 Z2953 113),(R Z6091 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z472,Z3992,Z7095,Z472⟩,⟨Z1392,Z4801,Z1392,Z1392⟩,⟨Z2331,Z5450,Z2331,Z2331⟩,⟨(R u63 Z3127 63),Z6255,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,Z4166,(R Z7220 u82 82),Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4913,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),Z5703,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z6558,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z6825,(R u1 Z40 1)⟩,⟨Z960,Z4496,(R Z7524 u88 88),Z960⟩,⟨(R u38 Z1933 38),Z5067,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z5955 u70 70),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3800,(R Z7000 u70 70),(R u79 Z331 79)⟩,⟨(R Z1204 u22 22),Z4714,Z7748,(R Z1204 u22 22)⟩,⟨(R Z2133 u106 106),Z5236,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2986,Z6136,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z519 15),Z4036,Z7129,(R u15 Z519 15)⟩,⟨(R u26 Z1408 26),Z4837,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2355,(R Z5492 u106 106),Z2355,Z2355⟩,⟨(R Z3200 u30 30),(R Z6362 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z726 15),Z4202,(R Z7265 u82 82),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4934,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R Z5737 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,Z6599,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R Z6889 u70 70),(R u1 Z102 1)⟩,⟨Z978,Z4536,(R Z7556 u88 88),Z978⟩,⟨Z2007,(R Z5120 u106 106),Z2007,Z2007⟩,⟨(R u127 Z2846 127),Z5996,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z370,Z3864,(R Z7033 u70 70),Z370⟩,⟨(R u26 Z1290 26),Z4743,Z7784,(R u26 Z1290 26)⟩,⟨Z2203,Z5267,Z2203,Z2203⟩,⟨(R u127 Z3049 127),(R Z6172 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4076,Z7157,(R Z587 u44 44)⟩,⟨Z1440,(R Z4876 u106 106),Z1440,Z1440⟩,⟨Z2384,Z5604,Z2384,Z2384⟩,⟨(R u63 Z3234 63),Z6418,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4244,(R Z7312 u88 88),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),Z4987,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,(R Z5818 u106 106),Z2594,Z2594⟩,⟨Z3432,Z6664,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3691,(R (R Z6914 u70 70) u82 82),(R Z165 u36 36)⟩,⟨Z1016,Z4634,Z7622,Z1016⟩,⟨Z2039,Z5168,Z2039,Z2039⟩,⟨(R Z2885 u54 54),(R Z6050 u70 70),(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,Z7058,(R u1 Z415 1)⟩,⟨Z1357,Z4765,Z7827,Z1357⟩,⟨(R u108 Z2287 108),Z5305,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3097 u44 44),(R Z6204 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z618,Z4118,(R (R Z7189 u82 82) u85 85),Z618⟩,⟨(R Z1499 u85 85),Z4893,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2454,Z5650,Z2454,Z2454⟩,⟨(R u127 Z3259 127),Z6478,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4348,Z7361,(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5009,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2652,(R Z5840 u106 106),Z2652,Z2652⟩,⟨Z3465,(R Z6731 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R Z6793 u88 88),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4456,(R Z7489 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,Z5051,Z1911,Z1911⟩,⟨Z2695,Z5870,Z2695,Z2695⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3760,(R Z6970 u70 70),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1181 u85 85),Z4682,Z7682,(R Z1181 u85 85)⟩,⟨Z2086,Z5191,Z2086,Z2086⟩,⟨Z2961,(R Z6103 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z481,Z4004,Z7101,Z481⟩,⟨(R u26 Z1396 26),Z4809,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2342,(R Z5457 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3151 127),Z6268,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4173,(R Z7231 u82 82),(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4917,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),Z5707,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),Z6567,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,Z6844,(R u1 Z44 1)⟩,⟨Z965,Z4504,(R Z7530 u88 88),Z965⟩,⟨(R u38 Z1942 38),Z5071,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z5960,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3829,(R Z7009 u70 70),(R u79 Z341 79)⟩,⟨(R u26 Z1236 26),Z4722,Z7755,(R u26 Z1236 26)⟩,⟨Z2142,Z5246,Z2142,Z2142⟩,⟨(R Z3013 u90 90),Z6142,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z545 79),Z4044,Z7134,(R u79 Z545 79)⟩,⟨Z1412,Z4845,Z1412,Z1412⟩,⟨(R u38 Z2359 38),Z5499,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u118 Z3211 118),(R Z6374 u88 88),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z731 15),Z4210,(R Z7272 u82 82),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4954,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z5741,Z2541,Z2541⟩,⟨Z3352,Z6615,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R Z6895 u70 70),(R u65 Z117 65)⟩,⟨Z982,Z4540,Z7571,Z982⟩,⟨Z2019,Z5126,Z2019,Z2019⟩,⟨(R u127 Z2852 127),Z6016,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z377,Z3874,(R (R Z7039 u82 82) u88 88),Z377⟩,⟨(R u26 Z1297 26),Z4748,Z7799,(R u26 Z1297 26)⟩,⟨(R u108 Z2218 108),Z5290,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3057 127),(R Z6182 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4092,Z7167,(R Z591 u44 44)⟩,⟨(R Z1444 u90 90),Z4880,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2398 u102 102),Z5628,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3239 63),Z6438,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4252,Z7320,(R u79 Z753 79)⟩,⟨(R u100 Z1796 100),Z4991,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2606 49),Z5823,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3437,Z6698,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3710,(R Z6922 u70 70),(R u100 Z177 100)⟩,⟨(R Z1021 u88 88),Z4642,Z7644,(R Z1021 u88 88)⟩,⟨(R u38 Z2046 38),(R Z5172 u106 106),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u118 Z2897 118),(R Z6062 u70 70),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3930,(R Z7072 u85 85),(R u65 Z440 65)⟩,⟨Z1364,Z4771,Z7839,Z1364⟩,⟨Z2300,Z5310,Z2300,Z2300⟩,⟨Z3106,(R Z6212 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z634 15),Z4124,(R (R Z7203 u82 82) u88 88),(R u15 Z634 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z4897,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2478,(R Z5656 u106 106),Z2478,Z2478⟩,⟨(R u127 Z3263 127),Z6534,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4356,Z7379,(R u79 Z786 79)⟩,⟨(R u100 Z1856 100),Z5030,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2668 u36 36),(R Z5846 u106 106),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3491,Z6742,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R Z6751 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z791 79),Z4366,(R Z7411 u85 85),(R u79 Z791 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5037 u106 106),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R Z2673 u36 36),(R Z5851 u106 106),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z184,Z3722,(R (R Z6934 u70 70) u85 85),Z184⟩,⟨(R Z1046 u22 22),(R Z4652 u106 106),Z7651,(R Z1046 u22 22)⟩,⟨(R u100 Z2063 100),(R Z5177 u106 106),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u49 Z2929 49),(R Z6071 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3974,(R Z7083 u88 88),(R u65 Z450 65)⟩,⟨Z1371,Z4778,Z1371,Z1371⟩,⟨Z2318,(R Z5436 u106 106),Z2318,Z2318⟩,⟨(R u108 Z3113 108),(R Z6230 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4142,(R (R Z7209 u82 82) u88 88),(R u79 Z648 79)⟩,⟨(R u94 Z1542 94),Z4902,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u108 Z2497 108),Z5683,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3268 63),Z6540,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3569,(R Z6805 u88 88),(R u65 Z32 65)⟩,⟨Z939,Z4468,(R Z7502 u88 88),Z939⟩,⟨(R Z1922 u102 102),Z5056,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z5886 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z300,Z3765,(R Z6979 u70 70),Z300⟩,⟨Z1191,Z4696,Z7738,Z1191⟩,⟨Z2109,Z5214,Z2109,Z2109⟩,⟨Z2977,Z6118,Z2977,Z2977⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4022 u106 106),Z7110,(R (R Z508 u90 90) u106 106)⟩,⟨Z1401,Z4827,Z1401,Z1401⟩,⟨Z2348,Z5463,Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R Z6310 u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z704,Z4180,(R Z7250 u82 82),Z704⟩,⟨(R Z1630 u30 30),Z4924,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2530 113),Z5730,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),Z6579,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3617,Z6868,(R (R Z87 u70 70) u82 82)⟩,⟨Z971,Z4522,(R Z7542 u88 88),Z971⟩,⟨Z1989,(R Z5095 u106 106),Z1989,Z1989⟩,⟨(R u63 Z2820 63),(R Z5976 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z353,Z3847,(R Z7016 u70 70),Z353⟩,⟨Z1277,Z4732,Z7767,Z1277⟩,⟨Z2153,Z5255,Z2153,Z2153⟩,⟨Z3018,Z6156,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),Z4054,Z7145,(R u79 Z557 79)⟩,⟨Z1427,(R Z4852 u106 106),Z1427,Z1427⟩,⟨Z2364,Z5505,Z2364,Z2364⟩,⟨(R u118 (R u94 Z3218 94) 118),(R Z6398 u88 88),(R u118 (R u94 Z3218 94) 118),(R u118 (R u94 Z3218 94) 118)⟩⟩,⟨⟨(R u15 Z741 15),Z4230,(R Z7282 u82 82),(R u15 Z741 15)⟩,⟨(R u38 Z1730 38),Z4962,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2550 49),Z5747,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,Z6632,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3675,(R (R (R Z6903 u70 70) u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z987,Z4550,Z7601,Z987⟩,⟨Z2028,Z5140,Z2028,Z2028⟩,⟨Z2877,(R Z6030 u70 70),Z2877,Z2877⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3879,(R Z7045 u82 82),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1308 26),Z4755,Z7807,(R u26 Z1308 26)⟩,⟨(R u108 Z2274 108),(R Z5295 u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3071,(R Z6195 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z605,Z4106,(R Z7176 u82 82),Z605⟩,⟨Z1467,(R Z4885 u106 106),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5638,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z6455,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4326,Z7336,(R u15 Z759 15)⟩,⟨Z1817,Z4999,Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z5832,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3454,(R Z6713 u70 70),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R Z6761 u82 82),(R u65 Z19 65)⟩,⟨Z810,Z4428,(R Z7431 u85 85),Z810⟩,⟨(R u100 Z1867 100),(R Z5041 u106 106),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2681 100),Z5858,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z188,Z3737,(R (R Z6951 u70 70) u88 88),Z188⟩,⟨Z1153,(R Z4662 u106 106),Z7663,Z1153⟩,⟨(R u100 Z2073 100),Z5184,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u113 Z2946 113),(R Z6080 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u26 Z465 26),Z3982,(R Z7089 u88 88),(R u26 Z465 26)⟩,⟨Z1388,Z4782,Z1388,Z1388⟩,⟨Z2328,Z5442,Z2328,Z2328⟩,⟨(R u108 Z3117 108),Z6244,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4158,(R Z7215 u82 82),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4908,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),Z5694,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),Z6548,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,Z6820,(R u1 Z37 1)⟩,⟨Z950,Z4484,(R Z7511 u88 88),Z950⟩,⟨(R u38 Z1928 38),Z5062,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2743 113),Z5915,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3793,(R Z6995 u70 70),(R u15 Z318 15)⟩,⟨Z1201,Z4708,Z7744,Z1201⟩,⟨Z2128,Z5220,Z2128,Z2128⟩,⟨(R u26 Z2981 26),Z6131,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z512,Z4030,Z7115,Z512⟩,⟨(R u26 Z1405 26),Z4834,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2352,Z5487,Z2352,Z2352⟩,⟨Z3177,(R Z6352 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u94 Z713 94),Z4188,(R Z7256 u82 82),(R u94 Z713 94)⟩,⟨(R Z1657 u88 88),(R Z4930 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2534 113),(R Z5734 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z6591,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z6882,(R u1 Z91 1)⟩,⟨Z975,Z4530,(R Z7549 u88 88),Z975⟩,⟨Z2002,Z5100,Z2002,Z2002⟩,⟨(R u127 Z2837 127),Z5991,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z366,Z3860,(R Z7023 u70 70),Z366⟩,⟨(R Z1285 u90 90),Z4738,Z7778,(R Z1285 u90 90)⟩,⟨(R Z2157 u44 44),Z5264,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3025 63),Z6167,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z576,Z4070,Z7152,Z576⟩,⟨Z1437,Z4856,Z1437,Z1437⟩,⟨(R u38 Z2368 38),Z5587,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u118 (R u94 Z3223 94) 118),Z6412,(R u118 (R u94 Z3223 94) 118),(R u118 (R u94 Z3223 94) 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4238,(R Z7307 u88 88),(R u79 Z745 79)⟩,⟨Z1782,Z4979,Z1782,Z1782⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5751,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3397,Z6659,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3684,(R (R Z6909 u70 70) u82 82),Z158⟩,⟨Z1004,Z4628,Z7614,Z1004⟩,⟨(R u38 Z2033 38),Z5146,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2882 u54 54),(R (R Z6035 u70 70) u82 82),(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z406,Z3883,(R Z7050 u82 82),Z406⟩,⟨Z1343,(R Z4761 u106 106),Z7819,Z1343⟩,⟨(R u108 Z2278 108),Z5301,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3094 u44 44),(R Z6200 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),Z4114,(R Z7185 u82 82),(R u108 Z610 108)⟩,⟨(R Z1471 u30 30),Z4890,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5643,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z6466,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4342 u106 106),Z7355,(R u15 Z763 15)⟩,⟨(R u100 Z1848 100),(R Z5005 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2636 113),Z5837,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R Z6721 u70 70),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,Z6767,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4448,(R Z7470 u85 85),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1875 38),Z5046,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2691,Z5864,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R (R Z6956 u70 70) u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1177 u85 85) u88 88),Z4676,Z7672,(R (R Z1177 u85 85) u88 88)⟩,⟨(R Z2080 u102 102),Z5188,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2955 113),(R Z6098 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u26 Z473 26),Z3998,Z7097,(R u26 Z473 26)⟩,⟨Z1393,Z4802,Z1393,Z1393⟩,⟨Z2338,Z5452,Z2338,Z2338⟩,⟨(R u63 Z3128 63),Z6256,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,Z4168,(R Z7224 u82 82),Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4914 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2516 49),Z5704,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3292 127),Z6559,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,Z6826,(R u1 Z41 1)⟩,⟨Z961,Z4498,(R Z7525 u88 88),Z961⟩,⟨(R u38 Z1935 38),Z5068,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u118 Z2790 118),(R Z5956 u70 70),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3823,(R Z7002 u70 70),(R u79 Z334 79)⟩,⟨(R Z1205 u22 22),Z4716,Z7750,(R Z1205 u22 22)⟩,⟨(R Z2134 u106 106),(R Z5240 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2992,Z6138,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z531 15),Z4038,Z7130,(R u15 Z531 15)⟩,⟨(R u26 Z1409 26),Z4838,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u38 Z2356 38),(R Z5493 u106 106),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R (R Z3201 u30 30) u54 54),(R Z6363 u88 88),(R (R Z3201 u30 30) u54 54),(R (R Z3201 u30 30) u54 54)⟩⟩,⟨⟨(R u15 Z727 15),Z4204,(R Z7268 u82 82),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4935,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z5738,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,Z6600,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R Z6891 u70 70),(R u1 Z104 1)⟩,⟨Z979,Z4537,(R Z7561 u88 88),Z979⟩,⟨Z2013,Z5123,Z2013,Z2013⟩,⟨(R u127 Z2847 127),Z6000,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z372,Z3866,(R Z7035 u70 70),Z372⟩,⟨(R u26 Z1291 26),(R Z4744 u106 106),Z7791,(R u26 Z1291 26)⟩,⟨(R Z2212 u44 44),(R Z5285 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),(R (R Z6174 u82 82) u85 85),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4078,Z7159,(R Z588 u44 44)⟩,⟨(R Z1441 u90 90),Z4877,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨Z2390,Z5605,Z2390,Z2390⟩,⟨(R u63 Z3235 63),Z6426,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4246,(R Z7313 u88 88),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),Z4988,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2596 49),(R Z5819 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3433,Z6672,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3697,(R (R Z6916 u70 70) u82 82),(R Z167 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4636,Z7629,(R (R Z1017 u82 82) u88 88)⟩,⟨Z2040,Z5169,Z2040,Z2040⟩,⟨(R u118 Z2886 118),(R Z6052 u70 70),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3894,Z7062,(R u1 Z426 1)⟩,⟨Z1361,Z4766,Z7829,Z1361⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5307,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3100 108),(R Z6206 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z619 15),Z4119,(R (R Z7190 u82 82) u85 85),(R u15 Z619 15)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z4894,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R Z2475 u44 44),Z5651,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3260 127),Z6480,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4350,Z7363,(R u15 Z767 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5010,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2654,(R Z5841 u106 106),Z2654,Z2654⟩,⟨Z3467,Z6735,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,(R Z6794 u88 88),(R u65 Z27 65)⟩,⟨(R Z887 u22 22),Z4458,(R Z7491 u88 88),(R Z887 u22 22)⟩,⟨Z1912,Z5052,Z1912,Z1912⟩,⟨Z2700,Z5871,Z2700,Z2700⟩⟩,⟨⟨Z249,Z3761,(R Z6972 u70 70),Z249⟩,⟨Z1187,Z4684,Z7684,Z1187⟩,⟨Z2087,Z5192,Z2087,Z2087⟩,⟨Z2965,Z6106,Z2965,Z2965⟩⟩,⟨⟨Z486,Z4006,Z7104,Z486⟩,⟨(R u26 Z1397 26),Z4810,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2343,Z5458,Z2343,Z2343⟩,⟨(R u127 Z3152 127),Z6272,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4174,(R Z7234 u82 82),(R Z695 u30 30)⟩,⟨Z1606,Z4918,Z1606,Z1606⟩,⟨(R u113 Z2526 113),(R Z5725 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),Z6568,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,Z6847,(R u1 Z45 1)⟩,⟨Z966,Z4506,(R Z7532 u88 88),Z966⟩,⟨(R (R u38 Z1945 38) u54 54),Z5072,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z5962 u82 82),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3830,(R Z7010 u70 70),(R u79 Z343 79)⟩,⟨(R u26 Z1241 26),Z4724,Z7756,(R u26 Z1241 26)⟩,⟨Z2143,Z5247,Z2143,Z2143⟩,⟨(R (R Z3014 u90 90) u106 106),Z6144,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4046,Z7136,(R u79 Z550 79)⟩,⟨Z1413,Z4846,Z1413,Z1413⟩,⟨Z2360,Z5501,Z2360,Z2360⟩,⟨(R u118 (R u94 Z3212 94) 118),(R Z6380 u88 88),(R u118 (R u94 Z3212 94) 118),(R u118 (R u94 Z3212 94) 118)⟩⟩,⟨⟨(R u15 Z732 15),Z4222,(R Z7274 u82 82),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4955,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z5743,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,Z6616,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R Z6897 u70 70),(R u65 Z118 65)⟩,⟨Z983,Z4542,Z7574,Z983⟩,⟨Z2022,Z5134,Z2022,Z2022⟩,⟨Z2855,Z6019,Z2855,Z2855⟩⟩,⟨⟨Z378,Z3875,(R Z7040 u82 82),Z378⟩,⟨(R u26 Z1298 26),Z4749,Z7800,(R u26 Z1298 26)⟩,⟨(R u108 Z2219 108),Z5291,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3061 127),(R Z6184 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4096 u106 106),Z7169,(R u108 Z595 108)⟩,⟨(R Z1446 u90 90),Z4881,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5631,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3242 63),Z6440,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4318,Z7325,(R u79 Z754 79)⟩,⟨(R u100 Z1797 100),Z4994,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2610 49),Z5824,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3439,Z6700,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3713,(R Z6925 u70 70),(R u100 Z180 100)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4644,Z7645,(R (R Z1022 u82 82) u88 88)⟩,⟨Z2050,(R Z5173 u106 106),Z2050,Z2050⟩,⟨(R u118 Z2899 118),(R Z6063 u70 70),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3950,(R Z7074 u85 85),(R u65 Z441 65)⟩,⟨Z1366,Z4772,Z7841,Z1366⟩,⟨Z2312,Z5311,Z2312,Z2312⟩,⟨(R u108 Z3107 108),(R Z6218 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z643,Z4130,(R (R Z7205 u82 82) u88 88),Z643⟩,⟨(R u94 (R u86 Z1535 86) 94),Z4898,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R Z2479 u44 44),Z5658,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3264,Z6535,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z787 79),Z4358,Z7380,(R u79 Z787 79)⟩,⟨(R u100 Z1857 100),Z5032,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2669,(R Z5847 u106 106),Z2669,Z2669⟩,⟨Z3495,Z6744,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z6752 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z792 79),Z4368,(R Z7416 u85 85),(R u79 Z792 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5038 u106 106),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2678,Z5853,Z2678,Z2678⟩⟩,⟨⟨(R u100 Z185 100),Z3724,(R (R Z6946 u70 70) u88 88),(R u100 Z185 100)⟩,⟨(R Z1048 u22 22),(R Z4656 u106 106),Z7656,(R Z1048 u22 22)⟩,⟨Z2064,Z5179,Z2064,Z2064⟩,⟨(R u49 Z2932 49),(R Z6072 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3976,(R Z7085 u88 88),(R u65 Z452 65)⟩,⟨Z1375,Z4779,Z1375,Z1375⟩,⟨Z2319,Z5439,Z2319,Z2319⟩,⟨(R u108 Z3114 108),(R Z6231 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4144,(R (R Z7211 u82 82) u88 88),(R u79 Z656 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z4903,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u108 Z2498 108),Z5686,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3269 63),Z6542,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,Z6811,(R u65 Z34 65)⟩,⟨Z940,Z4470,(R Z7505 u88 88),Z940⟩,⟨Z1923,Z5058,Z1923,Z1923⟩,⟨(R u118 (R u113 Z2731 113) 118),Z5890,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3767,(R Z6981 u70 70),(R u15 Z308 15)⟩,⟨Z1192,Z4698,Z7740,Z1192⟩,⟨Z2121,(R Z5215 u106 106),Z2121,Z2121⟩,⟨(R u26 Z2978 26),Z6120,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4024 u106 106),Z7111,(R (R Z509 u90 90) u106 106)⟩,⟨Z1402,Z4830,Z1402,Z1402⟩,⟨Z2349,Z5484,Z2349,Z2349⟩,⟨(R u127 Z3165 127),(R Z6311 u85 85),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4182,(R Z7251 u82 82),(R u94 Z707 94)⟩,⟨Z1631,Z4925,Z1631,Z1631⟩,⟨(R u113 Z2531 113),Z5731,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3316,Z6580,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z6870,Z88⟩,⟨Z972,Z4524,(R Z7543 u88 88),Z972⟩,⟨Z1990,Z5097,Z1990,Z1990⟩,⟨(R u63 Z2823 63),Z5978,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z356,Z3854,(R Z7018 u70 70),Z356⟩,⟨Z1280,Z4733,Z7769,Z1280⟩,⟨Z2154,Z5256,Z2154,Z2154⟩,⟨(R u63 Z3019 63),Z6159,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z562,Z4056,Z7146,Z562⟩,⟨Z1428,Z4853,Z1428,Z1428⟩,⟨(R u38 Z2365 38),Z5506,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u118 Z3220 118),Z6402,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z742 79),Z4232,(R Z7289 u82 82),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),Z4963,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2551 49),Z5748,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3393,Z6640,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R (R Z6904 u70 70) u82 82),(R u65 Z130 65)⟩,⟨Z988,Z4552,Z7604,Z988⟩,⟨Z2029,(R Z5141 u106 106),Z2029,Z2029⟩,⟨Z2878,(R Z6031 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3880,(R Z7046 u82 82),(R (R Z403 u70 70) u88 88)⟩,⟨(R (R u26 Z1311 26) u30 30),Z4756,Z7812,(R (R u26 Z1311 26) u30 30)⟩,⟨(R u108 Z2275 108),(R Z5296 u106 106),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3080,(R Z6196 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u108 Z606 108),Z4108,(R Z7178 u82 82),(R u108 Z606 108)⟩,⟨(R Z1468 u30 30),(R Z4886 u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5639,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z6456,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4328,Z7340,(R u15 Z760 15)⟩,⟨(R u100 Z1845 100),Z5000,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2633 113),Z5833,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,(R (R Z6714 u70 70) u82 82),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R Z6763 u82 82),(R u65 Z20 65)⟩,⟨Z811,Z4438,(R Z7433 u85 85),Z811⟩,⟨Z1871,Z5042,Z1871,Z1871⟩,⟨(R u100 Z2683 100),Z5859,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3738,(R (R Z6952 u70 70) u88 88),(R u1 Z200 1)⟩,⟨Z1154,(R Z4664 u106 106),Z7667,Z1154⟩,⟨(R u100 Z2074 100),Z5185,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u113 Z2947 113),(R Z6087 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u26 Z469 26),Z3984,(R Z7091 u88 88),(R u26 Z469 26)⟩,⟨Z1389,Z4783,Z1389,Z1389⟩,⟨Z2329,Z5443,Z2329,Z2329⟩,⟨Z3119,Z6246,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z660 79),Z4160,(R Z7217 u82 82),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4909,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),Z5699,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),Z6555,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,Z6822,(R u1 Z38 1)⟩,⟨Z951,(R Z4488 u106 106),(R Z7522 u88 88),Z951⟩,⟨(R u38 Z1929 38),Z5065,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u118 Z2781 118),Z5918,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3794,(R Z6997 u70 70),(R u15 Z320 15)⟩,⟨Z1202,Z4710,Z7745,Z1202⟩,⟨(R Z2130 u106 106),Z5221,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u26 Z2984 26),Z6132,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z517 15),Z4032,Z7117,(R u15 Z517 15)⟩,⟨(R u26 Z1406 26),Z4835,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u38 Z2353 38),(R Z5490 u106 106),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3198 u54 54),(R Z6354 u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u94 Z716 94),Z4194,(R Z7258 u82 82),(R u94 Z716 94)⟩,⟨Z1659,Z4932,Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R Z5735 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z6592,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R (R Z6884 u70 70) u82 82),(R u1 Z92 1)⟩,⟨Z976,Z4532,(R Z7551 u88 88),Z976⟩,⟨Z2004,Z5101,Z2004,Z2004⟩,⟨(R u127 Z2840 127),Z5992,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z367,Z3861,(R Z7026 u70 70),Z367⟩,⟨(R Z1286 u90 90),Z4739,Z7781,(R Z1286 u90 90)⟩,⟨(R Z2159 u44 44),Z5265,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3037 63),Z6168,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z579,Z4072,Z7154,Z579⟩,⟨Z1438,Z4857,Z1438,Z1438⟩,⟨Z2377,Z5596,Z2377,Z2377⟩,⟨(R u63 Z3232 63),Z6414,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4240,(R Z7308 u88 88),(R u79 Z746 79)⟩,⟨Z1783,Z4980,Z1783,Z1783⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5752,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3399,Z6660,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3686,(R (R Z6910 u70 70) u82 82),(R Z163 u36 36)⟩,⟨Z1005,Z4630,Z7615,Z1005⟩,⟨(R u38 Z2034 38),Z5147,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2883 u54 54),(R (R Z6036 u70 70) u82 82),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u1 Z411 1),Z3884,(R Z7052 u82 82),(R u1 Z411 1)⟩,⟨Z1355,Z4763,Z7820,Z1355⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5302,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3095 u44 44),(R Z6202 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z611 108),Z4116,(R Z7187 u82 82),(R u108 Z611 108)⟩,⟨(R u94 Z1479 94),Z4891,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5648,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),Z6468,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4344 u106 106),Z7356,(R u15 Z764 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5007,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2645,(R Z5838 u106 106),Z2645,Z2645⟩,⟨Z3462,(R Z6727 u70 70),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,Z6776,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4452,(R Z7471 u85 85),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1879 38),Z5047,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u100 Z2692 100),Z5865,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R (R Z6958 u70 70) u88 88),(R u65 Z233 65)⟩,⟨(R (R Z1179 u85 85) u88 88),Z4678,Z7674,(R (R Z1179 u85 85) u88 88)⟩,⟨Z2083,Z5189,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6099 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4000,Z7098,(R u26 Z475 26)⟩,⟨Z1394,(R Z4806 u106 106),Z1394,Z1394⟩,⟨Z2339,Z5453,Z2339,Z2339⟩,⟨(R u63 Z3138 63),Z6260,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4170,(R Z7226 u82 82),(R Z692 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4915,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2517 49),Z5705,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3293 127),Z6560,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,Z6828,(R u1 Z42 1)⟩,⟨Z963,Z4500,(R Z7527 u88 88),Z963⟩,⟨(R u38 Z1937 38),Z5069,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z5958,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3826,(R Z7005 u70 70),(R u79 Z335 79)⟩,⟨(R Z1208 u22 22),Z4718,Z7751,(R Z1208 u22 22)⟩,⟨Z2135,Z5243,Z2135,Z2135⟩,⟨Z3002,Z6139,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z543 79),Z4040,Z7131,(R u79 Z543 79)⟩,⟨(R u26 Z1410 26),Z4841,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u38 Z2357 38),Z5496,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R (R Z3203 u30 30) u54 54),(R Z6364 u88 88),(R (R Z3203 u30 30) u54 54),(R (R Z3203 u30 30) u54 54)⟩⟩,⟨⟨(R u15 Z728 15),Z4206,(R Z7269 u82 82),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4936,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),Z5739,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3335,Z6604,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R Z6893 u70 70),(R u65 Z115 65)⟩,⟨Z980,Z4538,(R Z7563 u88 88),Z980⟩,⟨Z2015,Z5124,Z2015,Z2015⟩,⟨(R u127 Z2849 127),Z6002,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z373,Z3868,(R Z7037 u82 82),Z373⟩,⟨(R u26 Z1292 26),Z4746,Z7793,(R u26 Z1292 26)⟩,⟨(R Z2214 u44 44),Z5288,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),(R (R Z6178 u82 82) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4080,Z7160,(R Z589 u44 44)⟩,⟨(R Z1442 u90 90),Z4878,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5606,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3237 63),Z6434,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4248,(R Z7317 u88 88),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),Z4989,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2597 49),(R Z5820 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,Z6691,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3699,(R (R Z6918 u70 70) u88 88),(R u100 Z174 100)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4638,Z7631,(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z2044 38),Z5170,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u118 Z2888 118),(R Z6054 u70 70),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3903,Z7067,(R u65 Z434 65)⟩,⟨Z1362,Z4767,Z7831,Z1362⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5308,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3101,(R Z6208 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z621 15),Z4120,(R (R Z7201 u82 82) u85 85),(R u15 Z621 15)⟩,⟨(R u94 Z1529 94),Z4895,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2476 u44 44),Z5652,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3261 127),Z6482,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4352,Z7370,(R u15 Z768 15)⟩,⟨(R u100 Z1854 100),Z5011,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2656,(R Z5842 u106 106),Z2656,Z2656⟩,⟨Z3488,Z6736,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3563,(R Z6799 u88 88),(R u65 Z28 65)⟩,⟨Z917,Z4460,(R Z7494 u88 88),Z917⟩,⟨(R Z1918 u102 102),Z5053,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2713 49),Z5872,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z258,Z3762,(R Z6974 u70 70),Z258⟩,⟨Z1188,Z4688,Z7686,Z1188⟩,⟨Z2104,Z5209,Z2104,Z2104⟩,⟨Z2968,Z6108,Z2968,Z2968⟩⟩,⟨⟨Z496,Z4008,Z7106,Z496⟩,⟨(R u26 Z1398 26),Z4811,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2344,Z5460,Z2344,Z2344⟩,⟨(R u127 Z3153 127),Z6280,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4175,(R Z7235 u82 82),(R Z696 u30 30)⟩,⟨(R Z1627 u30 30),Z4919,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2527 113),Z5726,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),Z6571,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z6863,(R u65 Z63 65)⟩,⟨Z967,Z4508,(R Z7535 u88 88),Z967⟩,⟨(R (R u38 Z1948 38) u54 54),Z5089,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨Z2806,(R Z5964 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),Z3831,(R Z7012 u70 70),(R u79 Z344 79)⟩,⟨(R u26 Z1242 26),Z4726,Z7758,(R u26 Z1242 26)⟩,⟨Z2144,Z5250,Z2144,Z2144⟩,⟨(R (R Z3015 u90 90) u106 106),Z6147,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4048,Z7138,(R u79 Z551 79)⟩,⟨Z1414,Z4847,Z1414,Z1414⟩,⟨Z2361,Z5502,Z2361,Z2361⟩,⟨(R u118 Z3214 118),(R Z6387 u88 88),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z734 15),Z4224,(R Z7275 u82 82),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4958,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z5744,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,Z6619,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R Z6898 u70 70),(R u65 Z126 65)⟩,⟨Z984,Z4544,Z7588,Z984⟩,⟨Z2024,Z5135,Z2024,Z2024⟩,⟨Z2859,Z6026,Z2859,Z2859⟩⟩,⟨⟨Z379,Z3876,(R Z7041 u82 82),Z379⟩,⟨(R u26 Z1302 26),Z4750,Z7802,(R u26 Z1302 26)⟩,⟨(R u108 Z2223 108),(R Z5292 u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3062 127),(R Z6186 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4098,Z7171,(R u108 Z600 108)⟩,⟨Z1447,Z4882,Z1447,Z1447⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5634 u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),Z6446,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4320,Z7331,(R u79 Z755 79)⟩,⟨(R u100 Z1798 100),(R Z4995 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2621 113),Z5826,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3445,Z6706,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z181,Z3716,(R Z6928 u70 70),Z181⟩,⟨Z1038,Z4646,Z7646,Z1038⟩,⟨(R Z2055 u36 36),(R Z5174 u106 106),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2910 u88 88),(R Z6064 u70 70),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3958,(R Z7078 u85 85),(R u65 Z446 65)⟩,⟨Z1367,Z4773,Z7850,Z1367⟩,⟨Z2313,Z5312,Z2313,Z2313⟩,⟨(R u108 Z3109 108),(R Z6219 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4132,(R (R Z7206 u82 82) u88 88),(R u79 Z645 79)⟩,⟨(R u94 Z1536 94),Z4899,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u108 Z2491 108),Z5659,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3265 63),Z6536,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4360,Z7387,(R u79 Z788 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5033,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2670 u36 36),(R Z5848 u106 106),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3496,Z6747,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R Z6757 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),Z4424,(R Z7422 u85 85),(R u79 Z793 79)⟩,⟨(R u100 Z1863 100),(R Z5039 u106 106),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2679 100),Z5855,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u100 Z186 100),Z3733,(R (R Z6947 u70 70) u88 88),(R u100 Z186 100)⟩,⟨Z1129,(R Z4658 u106 106),Z7657,Z1129⟩,⟨Z2065,Z5181,Z2065,Z2065⟩,⟨(R u113 Z2940 113),(R Z6076 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,Z3978,(R Z7087 u88 88),Z455⟩,⟨Z1376,Z4780,Z1376,Z1376⟩,⟨Z2326,Z5440,Z2326,Z2326⟩,⟨Z3115,(R Z6232 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z657 79),Z4146,(R (R Z7212 u82 82) u88 88),(R u79 Z657 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z4904,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u108 Z2499 108),(R Z5689 u106 106),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3270 63),Z6544,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z6817,Z35⟩,⟨Z941,Z4472,(R Z7508 u88 88),Z941⟩,⟨(R u38 Z1925 38),Z5060,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z5903,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,(R Z6993 u70 70),(R u15 Z309 15)⟩,⟨Z1199,Z4700,Z7741,Z1199⟩,⟨Z2122,Z5218,Z2122,Z2122⟩,⟨Z2979,Z6123,Z2979,Z2979⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4026,Z7112,(R (R Z510 u90 90) u106 106)⟩,⟨Z1403,(R Z4831 u106 106),Z1403,Z1403⟩,⟨(R u38 Z2350 38),Z5485,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3166 127),(R Z6336 u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4184,(R Z7253 u82 82),(R u94 Z709 94)⟩,⟨(R u94 Z1644 94),Z4926,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2532 113),(R Z5732 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,Z6587,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,Z6873,(R u1 Z89 1)⟩,⟨Z973,(R Z4526 u106 106),(R Z7545 u88 88),Z973⟩,⟨Z1999,Z5098,Z1999,Z1999⟩,⟨(R u63 Z2826 63),Z5982,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z359,Z3858,(R Z7019 u70 70),Z359⟩,⟨(R Z1282 u90 90),Z4734,Z7772,(R Z1282 u90 90)⟩,⟨Z2155,Z5260,Z2155,Z2155⟩,⟨(R u63 Z3023 63),Z6160,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z565,Z4062,Z7148,Z565⟩,⟨Z1429,Z4854,Z1429,Z1429⟩,⟨(R u38 Z2366 38),Z5507,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u118 (R u94 Z3221 94) 118),Z6410,(R u118 (R u94 Z3221 94) 118),(R u118 (R u94 Z3221 94) 118)⟩⟩,⟨⟨(R u79 Z743 79),Z4234,(R Z7291 u82 82),(R u79 Z743 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z4964,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5749,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3394,Z6644,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3682,(R (R Z6905 u70 70) u82 82),Z141⟩,⟨Z989,(R Z4622 u106 106),Z7608,Z989⟩,⟨Z2030,Z5144,Z2030,Z2030⟩,⟨(R Z2880 u54 54),(R Z6032 u70 70),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R Z404 u88 88),Z3881,(R Z7047 u82 82),(R Z404 u88 88)⟩,⟨(R (R u26 Z1314 26) u30 30),Z4757,Z7814,(R (R u26 Z1314 26) u30 30)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5297 u106 106),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3086,(R Z6198 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u108 Z607 108),Z4110,(R Z7180 u82 82),(R u108 Z607 108)⟩,⟨(R Z1469 u30 30),(R Z4887 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5640,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z6458,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4338,Z7342,(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5001,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2634 113),Z5834,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R Z6718 u70 70),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R Z6765 u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4440,(R Z7449 u85 85),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1873 38),Z5043,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2684,Z5862,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z201 1),Z3739,(R (R Z6953 u70 70) u88 88),(R u1 Z201 1)⟩,⟨Z1174,(R Z4668 u106 106),Z7669,Z1174⟩,⟨(R u100 Z2075 100),Z5186,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2952 113),(R Z6088 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u26 Z471 26),Z3990,(R Z7094 u88 88),(R u26 Z471 26)⟩,⟨Z1390,Z4800,Z1390,Z1390⟩,⟨Z2330,(R Z5447 u106 106),Z2330,Z2330⟩,⟨Z3124,Z6248,Z3124,Z3124⟩⟩,⟨⟨Z669,(R Z4164 u106 106),(R Z7218 u82 82),Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4910,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),Z5702,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),Z6556,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z6823,(R u1 Z39 1)⟩,⟨Z952,Z4492,(R Z7523 u88 88),Z952⟩,⟨(R u38 Z1931 38),(R Z5066 u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z5954 u70 70),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3799,(R Z6998 u70 70),(R u79 Z328 79)⟩,⟨(R Z1203 u22 22),Z4712,Z7747,(R Z1203 u22 22)⟩,⟨(R Z2131 u106 106),Z5235,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u26 Z2985 26),Z6135,(R u26 Z2985 26),(R u26 Z2985 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4034,Z7128,(R u15 Z518 15)⟩,⟨(R u26 Z1407 26),Z4836,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2354,(R Z5491 u106 106),Z2354,Z2354⟩,⟨(R (R Z3199 u30 30) u54 54),(R Z6356 u88 88),(R (R Z3199 u30 30) u54 54),(R (R Z3199 u30 30) u54 54)⟩⟩,⟨⟨(R Z719 u70 70),Z4196,(R Z7264 u82 82),(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4933,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R Z5736 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,Z6598,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R (R Z6887 u70 70) u88 88),(R u1 Z100 1)⟩,⟨Z977,Z4534,(R Z7553 u88 88),Z977⟩,⟨Z2006,Z5116,Z2006,Z2006⟩,⟨(R u127 Z2841 127),Z5995,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z369,Z3863,(R Z7031 u70 70),Z369⟩,⟨Z1287,Z4740,Z7783,Z1287⟩,⟨Z2189,Z5266,Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R Z6170 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z586,Z4074,Z7155,Z586⟩,⟨Z1439,Z4858,Z1439,Z1439⟩,⟨Z2378,(R Z5601 u106 106),Z2378,Z2378⟩,⟨(R u63 Z3233 63),Z6416,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4242,(R Z7310 u88 88),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),(R Z4984 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2575 113),(R Z5817 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,Z6663,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3688,(R (R Z6913 u70 70) u82 82),(R Z164 u36 36)⟩,⟨Z1006,Z4632,Z7617,Z1006⟩,⟨Z2038,Z5166,Z2038,Z2038⟩,⟨Z2884,(R Z6040 u70 70),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z414 1),Z3885,Z7055,(R u1 Z414 1)⟩,⟨Z1356,Z4764,Z7822,Z1356⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5303,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3096 u44 44),(R Z6203 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z612,Z4117,(R (R (R Z7188 u82 82) u85 85) u88 88),Z612⟩,⟨(R u94 Z1480 94),Z4892,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5649,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z6472,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4346,Z7359,(R u15 Z765 15)⟩,⟨(R u100 Z1851 100),Z5008,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2647,(R Z5839 u106 106),Z2647,Z2647⟩,⟨Z3463,(R Z6730 u70 70),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R Z6781 u85 85),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4454,(R Z7485 u85 85),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1887,Z5050,Z1887,Z1887⟩,⟨(R u100 Z2693 100),Z5869,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3759,(R Z6967 u70 70),(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),Z4680,Z7677,(R Z1180 u88 88)⟩,⟨Z2084,Z5190,Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R Z6102 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4002,Z7100,(R u26 Z478 26)⟩,⟨(R u26 Z1395 26),Z4807,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2340,Z5456,Z2340,Z2340⟩,⟨(R u63 Z3140 63),Z6264,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z693,Z4172,(R Z7228 u82 82),Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4916,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z5706,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),Z6566,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,Z6842,(R u1 Z43 1)⟩,⟨Z964,Z4502,(R Z7528 u88 88),Z964⟩,⟨(R u38 Z1939 38),Z5070,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z5959,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3828,(R Z7008 u70 70),(R u79 Z340 79)⟩,⟨Z1235,Z4720,Z7753,Z1235⟩,⟨Z2141,Z5245,Z2141,Z2141⟩,⟨(R Z3012 u106 106),Z6140,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z544 79),Z4042,Z7133,(R u79 Z544 79)⟩,⟨Z1411,(R Z4842 u106 106),Z1411,Z1411⟩,⟨Z2358,Z5497,Z2358,Z2358⟩,⟨(R u118 Z3208 118),(R Z6372 u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z730 15),Z4208,(R Z7271 u82 82),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4953,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z5740,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,Z6608,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R Z6894 u70 70),(R u65 Z116 65)⟩,⟨Z981,Z4539,(R Z7565 u88 88),Z981⟩,⟨Z2016,Z5125,Z2016,Z2016⟩,⟨(R u127 Z2850 127),Z6008,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z375,Z3873,(R (R Z7038 u82 82) u85 85),Z375⟩,⟨(R u26 Z1296 26),Z4747,Z7797,(R u26 Z1296 26)⟩,⟨(R u108 Z2217 108),Z5289,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3056 127),(R (R Z6180 u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4090,Z7162,(R Z590 u44 44)⟩,⟨(R Z1443 u90 90),Z4879,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5607,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3238 63),Z6436,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4250,(R Z7319 u88 88),(R u79 Z751 79)⟩,⟨Z1791,Z4990,Z1791,Z1791⟩,⟨(R u49 Z2598 49),(R Z5822 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,Z6692,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3703,(R Z6920 u70 70),(R u100 Z176 100)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4640,Z7643,(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z2045 38),Z5171,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u118 Z2896 118),(R Z6056 u70 70),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3927,(R Z7069 u85 85),(R u65 Z437 65)⟩,⟨Z1363,Z4769,Z7837,Z1363⟩,⟨Z2295,Z5309,Z2295,Z2295⟩,⟨(R u108 Z3105 108),(R Z6211 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4122,(R (R Z7202 u82 82) u88 88),(R u15 Z622 15)⟩,⟨(R u94 Z1530 94),Z4896,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2477 u44 44),Z5655,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3262 127),Z6490,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z785 79),Z4354,Z7374,(R u79 Z785 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5029 u106 106),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2665,(R Z5843 u106 106),Z2665,Z2665⟩,⟨Z3489,Z6738,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3564,(R Z6802 u88 88),(R u65 Z29 65)⟩,⟨Z922,Z4462,(R Z7498 u88 88),Z922⟩,⟨(R Z1919 u102 102),Z5054,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2717 49),(R Z5879 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3763,(R Z6975 u70 70),(R u38 Z262 38)⟩,⟨Z1189,Z4692,Z7734,Z1189⟩,⟨Z2107,Z5210,Z2107,Z2107⟩,⟨(R u26 Z2969 26),(R Z6110 u85 85),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R Z506 u90 90),Z4018,Z7108,(R Z506 u90 90)⟩,⟨Z1399,Z4812,Z1399,Z1399⟩,⟨Z2345,Z5461,Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z6290,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4176,(R Z7237 u82 82),(R Z697 u30 30)⟩,⟨(R Z1628 u30 30),Z4920,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2528 113),Z5728,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),Z6572,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,Z6865,(R u65 Z65 65)⟩,⟨Z969,Z4510,(R Z7539 u88 88),Z969⟩,⟨Z1977,Z5091,Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z5968,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3832,(R Z7013 u70 70),(R u79 Z346 79)⟩,⟨Z1273,Z4728,Z7763,Z1273⟩,⟨Z2145,(R Z5251 u106 106),Z2145,Z2145⟩,⟨(R (R Z3016 u90 90) u106 106),Z6148,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4050,Z7139,(R u79 Z555 79)⟩,⟨Z1425,Z4848,Z1425,Z1425⟩,⟨(R u38 Z2362 38),Z5503,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3215,(R Z6388 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z735 15),(R Z4226 u106 106),(R Z7277 u82 82),(R u15 Z735 15)⟩,⟨Z1712,(R Z4959 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2545 49),Z5745,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,Z6620,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R Z6900 u70 70),(R u65 Z127 65)⟩,⟨Z985,Z4546,Z7593,Z985⟩,⟨Z2025,Z5136,Z2025,Z2025⟩,⟨Z2866,Z6027,Z2866,Z2866⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3877,(R Z7043 u82 82),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1303 26),Z4751,Z7804,(R u26 Z1303 26)⟩,⟨Z2241,(R Z5293 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z6188 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4100,(R (R Z7174 u82 82) u88 88),(R u108 Z601 108)⟩,⟨Z1464,(R Z4883 u106 106),Z1464,Z1464⟩,⟨Z2401,(R Z5635 u106 106),Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z6448,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4322,Z7333,(R u79 Z757 79)⟩,⟨(R u100 Z1800 100),Z4997,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2622 113),Z5827,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3451,Z6707,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3718,(R Z6929 u70 70),(R u100 Z182 100)⟩,⟨(R Z1044 u22 22),Z4648,Z7648,(R Z1044 u22 22)⟩,⟨(R u100 Z2061 100),(R Z5175 u106 106),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u49 Z2920 49),(R Z6067 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3959,(R Z7081 u85 85),(R u65 Z447 65)⟩,⟨Z1369,Z4776,Z1369,Z1369⟩,⟨Z2314,Z5431,Z2314,Z2314⟩,⟨(R u108 Z3111 108),(R Z6220 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4138,(R (R Z7207 u82 82) u88 88),(R u79 Z646 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z4900,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u108 Z2492 108),Z5660,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3266 63),Z6538,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z789 79),Z4362,Z7394,(R u79 Z789 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5035,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R Z2671 u36 36),(R Z5849 u106 106),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3498,(R Z6748 u82 82),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36981 ok36981)
