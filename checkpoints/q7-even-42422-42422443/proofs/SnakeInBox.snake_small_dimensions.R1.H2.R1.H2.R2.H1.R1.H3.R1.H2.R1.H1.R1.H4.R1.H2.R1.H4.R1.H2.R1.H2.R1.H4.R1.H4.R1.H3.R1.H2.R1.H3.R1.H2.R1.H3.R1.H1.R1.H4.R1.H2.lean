import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s38783 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490077) (lf 8117513246216660074546) (lf 90117)) (node (lf 221207) (lf 7084234350616960499728) (lf 221207) (lf 221207)) (node (lf 99740291179273090748661770) (lf 8043708269816829296716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 7305739390291907379208) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740061028098481635332) (lf 3211591) (lf 8560280149878373056580) (lf 9740061028098481635332)) (node (lf 57728185999399) (lf 7527136356769936703512) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605361377491) (lf 118760074313740) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 882806686598234124) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570224147) (lf 3408241) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 927847081589604392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 97863783407666) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 7969795161945964691476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84628054144109948558278664) (lf 117660831105064) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 2072733) (lf 864791189650931766) (lf 2072733) (lf 2072733)) (node (lf 1925351) (lf 118754504335448) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 8117396146029278461990) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597575) (lf 3260711) (lf 8117450199120411656248) (lf 1597575)) (node (lf 1564815) (lf 95667175669776) (lf 1564815) (lf 1564815)) (node (lf 59928551710789) (lf 107764958093380) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 8117459179931387346952) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2885902347) (lf 3490127) (lf 1098987168515063878) (lf 2885902347)) (node (lf 11142328850567594852366) (lf 10469310492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 860288693830090772) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676543674628493180980) (lf 1098986069003108364) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46731190509587) (lf 3539321) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772813353) (lf 131948912214056) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020317460381850) (lf 891820491177246788) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8389615675) (lf 7969876226739257507860) (lf 8389615675) (lf 8389615675))) (node (node (lf 119309428007061) (lf 13086916660) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581241) (lf 119859250413626) (lf 1581241) (lf 1581241)) (node (lf 7852630117) (lf 134148204101727) (lf 7852630117) (lf 7852630117)) (node (lf 2105593) (lf 9002983976757023670310) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4630683653) (lf 3227955) (lf 8117513249515194957880) (lf 4630683653)) (node (lf 1368227) (lf 131951059927056) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 909832137216704520) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 972852293551194120) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973575) (lf 3293529) (lf 8560262143176444936274) (lf 1140973575)) (node (lf 32439284441139) (lf 113260167282716) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748167) (lf 860285396503117862) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130803) (lf 115455969345548) (lf 16712130803) (lf 16712130803))) (node (node (lf 85772108734610) (lf 878287698908119056) (lf 85772108734610) (lf 85772108734610)) (node (lf 66524816023593) (lf 12214255668) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353243) (lf 945864779774967878) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 9002920916466635718676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644171) (lf 102265520816186) (lf 3959644171) (lf 3959644171)) (node (lf 11953940565911115702338) (lf 9298077853035035983936) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7986798631) (lf 6789068426640514777096) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 990899676335603754) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 9002902928456405270596) (lf 10134560903)) (node (lf 10846928735012546469894) (lf 918817891967893528) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1695889) (lf 81370235961356) (lf 1695889) (lf 1695889)) (node (lf 2105585) (lf 1044916484389896204) (lf 2105585) (lf 2105585))) (node (node (lf 9346855575561) (lf 3228003) (lf 9003056064037875679324) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 102258474123304) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106603545) (lf 107758515421226) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643749955258445950943320) (lf 7453232284685629177876) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159251) (lf 819744752848519196) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909034) (lf 16107044916) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2105561) (lf 111063493083210) (lf 2105561) (lf 2105561)) (node (lf 1056887) (lf 801731996492840998) (lf 1056887) (lf 1056887))) (node (node (lf 10478164982626875818004) (lf 16107724912) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12027736550504384708614) (lf 14362001492) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 8560036922513145774088) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522833) (lf 7748515314347014651954) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 548871) (lf 3440927) (lf 8560262125584258891826) (lf 548871)) (node (lf 778263) (lf 702640710196887568) (lf 778263) (lf 778263)) (node (lf 113813212455051) (lf 1117004865827668044) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960491) (lf 8117396129536604045320) (lf 7449960491) (lf 7449960491))) (node (node (lf 684626317392527492) (lf 3342663) (lf 9003056050843736145988) (lf 684626317392527492)) (node (lf 7046766601) (lf 113259898847256) (lf 7046766601) (lf 7046766601)) (node (lf 1089988771729391762) (lf 127556167467020) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867123) (lf 972878680487821324) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 82814444134824463330082835) (lf 3506545) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 13825065000) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 882810542673657912) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956054201) (lf 9002812830075578630164) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84628054252200188107194376) (lf 107214061076526) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516155) (lf 119858981978166) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1044956072647655516) (lf 1990891) (lf 1990891)) (node (lf 1153058960071049406) (lf 7453367402570055188518) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 1335443) (lf 3457321) (lf 7748524324844804292664) (lf 1335443)) (node (lf 4362346525) (lf 100065222246416) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710733) (lf 105012487356424) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211023) (lf 7748542312855034740744) (lf 7584211023) (lf 7584211023))) (node (node (lf 111061010333835) (lf 3227987) (lf 9002956974950468698186) (lf 111061010333835)) (node (lf 16040452239) (lf 95667980976156) (lf 16040452239) (lf 16040452239)) (node (lf 64327403610181) (lf 909832138022010900) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982863588) (lf 1044943972181000204) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558553) (lf 11677368366) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 945863680263340100) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 9002893894868871446548) (lf 16980599019) (lf 16980599019))) (node (node (lf 119309428007049) (lf 837769597188259894) (lf 119309428007049) (lf 119309428007049)) (node (lf 17248559289) (lf 918836584202731578) (lf 17248559289) (lf 17248559289)) (node (lf 958565) (lf 828737101985054728) (lf 958565) (lf 958565)) (node (lf 2105537) (lf 1098969576329019430) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 8560262128882793775160) (lf 13221666949)) (node (lf 160532187643908) (lf 9298077826646756917264) (lf 160532187643908) (lf 160532187643908)) (node (lf 12322920488879339913230) (lf 972852292208812040) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084186217) (lf 9003001974662858768392) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301723143) (lf 3473755) (lf 990907373990936658) (lf 5301723143)) (node (lf 32439284424723) (lf 131951865233436) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441649815) (lf 909818390569893926) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 118754504278028) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 10939924496) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 1116992771199516724) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353229) (lf 1044943972181205062) (lf 16980353229) (lf 16980353229)) (node (lf 14020102025499227553884) (lf 945837292856688660) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12550643867) (lf 105564055699520) (lf 12550643867) (lf 12550643867)) (node (lf 97926681115943859833552900) (lf 13690896460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 7748299118475156291592) (lf 15638257863) (lf 15638257863)) (node (lf 3227913) (lf 1044953867785797674) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 8560199085085080240196) (lf 13355835527)) (node (lf 100617059360903) (lf 864774695634239512) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 105015306240012) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 828753594659684364) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784716) (lf 3178857) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3557187605) (lf 5637570600) (lf 3557187605) (lf 3557187605)) (node (lf 1549287205854937112) (lf 120952655151146) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 113643749955258445145505848) (lf 8560036929110215540756) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429905047) (lf 13087506460) (lf 14429905047) (lf 14429905047)) (node (lf 16845856947) (lf 1135019264605519924) (lf 16845856947) (lf 16845856947)) (node (lf 876645) (lf 972892981051457618) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 1098969576328478758) (lf 1007727) (lf 1007727))) (node (node (lf 10537361557) (lf 16913031292) (lf 10537361557) (lf 10537361557)) (node (lf 1035945575865442498) (lf 16912449620) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196222757368004648) (lf 990866690986557448) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277077) (lf 882803390747803698) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 9003001997752602951730) (lf 1106053)) (node (lf 1319063) (lf 8855139796094808195088) (lf 1319063) (lf 1319063)) (node (lf 129206509461643) (lf 9298239989218691383372) (lf 129206509461643) (lf 129206509461643)) (node (lf 137454927306954) (lf 7453367386077380771848) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 83572548509828) (lf 3260747) (lf 9002920943954426413126) (lf 83572548509828)) (node (lf 58827831894059) (lf 131951596797976) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972369477) (lf 134153237331980) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867061) (lf 1098979471933243404) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 3277173) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 16107044904) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855819) (lf 990893079265796152) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812229816) (lf 7748461254658811691028) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715094462601) (lf 107214597963828) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564859) (lf 918834385179476022) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 1098999263142838335) (lf 1990819) (lf 1990819)) (node (lf 8658067521) (lf 882796793678037030) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3309867) (lf 9002902921859335503928) (lf 872488965)) (node (lf 10805813401) (lf 105562780467216) (lf 10805813401) (lf 10805813401)) (node (lf 59929625468941) (lf 860278797419986952) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 9002920909869565952008) (lf 16175194347) (lf 16175194347))) (node (node (lf 42333143965709) (lf 3359063) (lf 9002983996548232970314) (lf 42333143965709)) (node (lf 1433745) (lf 85767544537116) (lf 1433745) (lf 1433745)) (node (lf 51132995510293) (lf 972858889748545556) (lf 51132995510293) (lf 51132995510293)) (node (lf 138555110105316) (lf 972888576092618764) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 83418980840616371656237074) (lf 3539325) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524279136281) (lf 112161863598126) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556749) (lf 1044942878508122180) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846315707) (lf 8117459186528457113620) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822186296669536392) (lf 13087719478) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 614467) (lf 12885590080) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 972852292208394248) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 1098976173398310954) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3473719) (lf 990893080339775544) (lf 2617319431)) (node (lf 160535408967684) (lf 7084252369413516525592) (lf 160535408967684) (lf 160535408967684)) (node (lf 16040714439) (lf 990896930509520904) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200723048) (lf 747678904554258444) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745239183) (lf 3244381) (lf 1098993765584830546) (lf 11745239183)) (node (lf 11289920813158069854226) (lf 8043699236229295472668) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 135804116066455) (lf 990883183862710310) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 1098999263142838284) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 878301993096364056) (lf 3691175955) (lf 3691175955)) (node (lf 105565532897432) (lf 918839882200645684) (lf 105565532897432) (lf 105565532897432)) (node (lf 1135028616763637916) (lf 1098987168514957382) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16980599029) (lf 972858890620960788) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550627467) (lf 13826023502) (lf 12550627467) (lf 12550627467)) (node (lf 1026932878448541828) (lf 136353133035596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 666607518889443336) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 7231952437086679138354) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 8117513256112264724548) (lf 7305658333200028598407)) (node (lf 1035927981531652258) (lf 1080947480969248792) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033618214931) (lf 107764957872140) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 101158828195852) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715081) (lf 3342697) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864341) (lf 12214255656) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711885015) (lf 882803388063408178) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554745) (lf 828743699055067156) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31337759301641) (lf 4496719912) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581243) (lf 119852807913524) (lf 1581243) (lf 1581243)) (node (lf 942187) (lf 1044950569250971730) (lf 942187) (lf 942187)) (node (lf 909407) (lf 7969795171841569341478) (lf 909407) (lf 909407))) (node (node (lf 121506840682645) (lf 117660831105108) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 138552827412566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 6789203534629336137736) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408153) (lf 7969885250431186681906) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 7305793459875714990136) (lf 1597573)) (node (lf 1269903) (lf 9664004112) (lf 1269903) (lf 1269903)) (node (lf 8634058123378647646346) (lf 8043744299713359953998) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930637) (lf 8560172030501967134728) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885787659) (lf 3359055) (lf 9002983994349209714758) (lf 2885787659)) (node (lf 1342130966965346314) (lf 8043699234030272217112) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 64327672045651) (lf 81370236141588) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329169461) (lf 972885277557686284) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161240211) (lf 3375481) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1080976068271767592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020867820241098) (lf 105015709368376) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056315) (lf 828743702544842772) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349909) (lf 1597492) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441187619047669792) (lf 112162668904506) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315726437) (lf 127550597431391) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 8560199068592405823526) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 8560199078488010473528) (lf 1409392645)) (node (lf 12953329817) (lf 113259361976336) (lf 12953329817) (lf 12953329817)) (node (lf 121509793849541) (lf 860288693024784392) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 945830695786921992) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474035109892) (lf 3490135) (lf 1044946171472969802) (lf 9887797112474035109892)) (node (lf 1974465) (lf 102265050841116) (lf 1974465) (lf 1974465)) (node (lf 48934106587207) (lf 1044916484390510612) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 1098989367538040844) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638497305) (lf 131953073193006) (lf 31339638497305) (lf 31339638497305)) (node (lf 12839492372788973043788) (lf 1098986074036666436) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 9298289549712696230074) (lf 7969903248337021779988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378259) (lf 1080963977066709046) (lf 1946378259) (lf 1946378259)) (node (lf 1663171) (lf 136352327729216) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1098953083653816328) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 990893079265738794) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 1098979471933669432) (lf 4764917767)) (node (lf 56628003282983) (lf 83566373699608) (lf 56628003282983) (lf 56628003282983)) (node (lf 1071970524325265550) (lf 74774039224328) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974511) (lf 909808493555515404) (lf 1974511) (lf 1974511))) (node (node (lf 13892706439) (lf 3318163) (lf 1044953868054364248) (lf 13892706439)) (node (lf 837769598262853778) (lf 9298140883638609985564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108004270018969750) (lf 1098969576328912934) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 66528306077785) (lf 747678904822841364) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10268893331) (lf 963859940656201752) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780440) (lf 13825065012) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810649) (lf 990902981514461258) (lf 1810649) (lf 1810649)) (node (lf 17249050845) (lf 9003001981259928535060) (lf 17249050845) (lf 17249050845))) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 119860592590926) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 7231871349203642138632) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 828760195219259442) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541666230281) (lf 3260741) (lf 8117540277710028996676) (lf 22541666230281)) (node (lf 3825541159) (lf 819738700702728216) (lf 3825541159) (lf 3825541159)) (node (lf 102157552558725185994768402) (lf 111063492804620) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 990889780730806284) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 12482723880) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006220952) (lf 972882534818578482) (lf 136354006220952) (lf 136354006220952)) (node (lf 141303956283625) (lf 7231925398996240449556) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31338296188937) (lf 1335336) (lf 31338296188937) (lf 31338296188937)) (node (lf 16980074653) (lf 102266795671606) (lf 16980074653) (lf 16980074653)) (node (lf 1925349) (lf 990910671653404760) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 7231952430489609371686) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 1117010368419266646) (lf 270363) (lf 270363)) (node (lf 43435877294091) (lf 136355548954736) (lf 43435877294091) (lf 43435877294091)) (node (lf 136355080093924) (lf 7969795155348894924808) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522841) (lf 7969903264829696196658) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 8560235103986494619698) (lf 155653)) (node (lf 221199) (lf 83572547584016) (lf 221199) (lf 221199)) (node (lf 99740291233316286277107722) (lf 963882476215369804) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255283307) (lf 7453313342881852227592) (lf 8255283307) (lf 8255283307))) (node (node (lf 9740061028098951421956) (lf 3227975) (lf 990899677409542212) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 864774696976515096) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361344659) (lf 118753631862796) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 891813885987192844) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422773267) (lf 3441009) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957927) (lf 105558753935400) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 1098976173398417458) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641107641) (lf 8117369114535909539860) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84628054252200188107210772) (lf 136350381572136) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138551351525532) (lf 9150449851752004452406) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990887) (lf 1098997064119550015) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 8560118003799113007142) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204363) (lf 3309863) (lf 8560172056890246201400) (lf 1204363)) (node (lf 855771900466610318) (lf 9664102416) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 42336231399437) (lf 118760074371160) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 3539279) (lf 8117513259410799607882) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 918820090991149084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076869) (lf 882810540257738772) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028083) (lf 909835981346619404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 136347495596072) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 891820484734795844) (lf 1810525) (lf 1810525)) (node (lf 8255332411) (lf 8117450179329202356244) (lf 8255332411) (lf 8255332411))) (node (node (lf 101715631349897) (lf 117658683621428) (lf 101715631349897) (lf 101715631349897)) (node (lf 1581217) (lf 131953878499386) (lf 1581217) (lf 1581217)) (node (lf 7315693637) (lf 666607512983797768) (lf 7315693637) (lf 7315693637)) (node (lf 17249018049) (lf 8560280133385698639910) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 565253) (lf 3277107) (lf 8560235107285029503032) (lf 565253)) (node (lf 1466531) (lf 136349106503696) (lf 1466531) (lf 1466531)) (node (lf 43435743043599) (lf 909801897895477256) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 9002983960264349253640) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 3342681) (lf 972892975481421906) (lf 3154255887)) (node (lf 63225610018867) (lf 10469670940) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804250415315) (lf 860288695038050342) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130791) (lf 1098993765584617484) (lf 16712130791) (lf 16712130791))) (node (node (lf 83572884127876) (lf 89619861667856) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524816023577) (lf 918834384642424884) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853149) (lf 972886377539240006) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 7969939277134040809492) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 12886237248) (lf 6107389979) (lf 6107389979)) (node (lf 11953868503918561476612) (lf 1116998268757901376) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6912794663) (lf 7231790284410349322248) (lf 6912794663) (lf 6912794663)) (node (lf 3457287) (lf 1044942872669356074) (lf 3457287) (lf 3457287)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 7748542345840383574084) (lf 11208302727)) (node (lf 10847144912193109426215) (lf 83568521183256) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1974477) (lf 105014500835340) (lf 1974477) (lf 1974477)) (node (lf 1990771) (lf 81371108376588) (lf 1990771) (lf 1990771))) (node (node (lf 18143082815497) (lf 3260771) (lf 1098999263142969436) (lf 18143082815497)) (node (lf 3825639475) (lf 105557411659816) (lf 3825639475) (lf 3825639475)) (node (lf 66526426882073) (lf 108864469516330) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950943288) (lf 7748380189865518874644) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 837759151358033948) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 16643981364) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777825) (lf 111057922941002) (lf 1777825) (lf 1777825)) (node (lf 1056879) (lf 828753594659717158) (lf 1056879) (lf 1056879))) (node (node (lf 10478164982626875817996) (lf 16644333688) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98531217821735768159698950) (lf 14630469716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860044900) (lf 747672312182259720) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391763) (lf 7969876243231931924530) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 155659) (lf 3473695) (lf 9002983983354093436978) (lf 155659)) (node (lf 778255) (lf 7084252365015470014480) (lf 778255) (lf 778255)) (node (lf 120410282221707) (lf 1135019264605585484) (lf 120410282221707) (lf 120410282221707)) (node (lf 7181262891) (lf 8560117987306438590472) (lf 7181262891) (lf 7181262891))) (node (node (lf 79174032212100) (lf 3162443) (lf 1098986069003436100) (lf 79174032212100)) (node (lf 57728185999369) (lf 10201235480) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970752647314) (lf 127550328922124) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306159701) (lf 990893079265738764) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10134659219) (lf 3539313) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 688168) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 882806688410271800) (lf 138003542139083) (lf 138003542139083)) (node (lf 136904835801273) (lf 7231952420594004721684) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84122774184073) (lf 11678277678) (lf 84122774184073) (lf 84122774184073)) (node (lf 516151) (lf 131953610063926) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 1044956066809110620) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 7748515307749944885286) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3506473) (lf 7969885253729721565240) (lf 1597587)) (node (lf 2214797329) (lf 819734302656217104) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468997) (lf 74773166129160) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 7969903241739952013320) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 3277139) (lf 8117540281008563880010) (lf 15944059559947)) (node (lf 131403384938639) (lf 819740897712701468) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 909808494965243924) (lf 48933972254741) (lf 48933972254741)) (node (lf 138555110105330) (lf 108858899480588) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 46732801122309) (lf 3416479) (lf 46732801122309) (lf 46732801122309)) (node (lf 66524816023607) (lf 927837185984856110) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605901) (lf 972885278027612228) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599003) (lf 7453376399873705295892) (lf 16980599003) (lf 16980599003))) (node (node (lf 6789122479188201341064) (lf 864791194952532022) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1597507) (lf 981886979388637242) (lf 1597507) (lf 1597507)) (node (lf 827461) (lf 882780298318807048) (lf 827461) (lf 827461)) (node (lf 3162371) (lf 828760191729549354) (lf 3162371) (lf 3162371)))) (node (node (node (lf 107762072748165) (lf 3359031) (lf 972878681830260792) (lf 107762072748165)) (node (lf 160535408967720) (lf 8043708236831480463376) (lf 160535408967720) (lf 160535408967720)) (node (lf 13893198023) (lf 972882532000006152) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132323242088) (lf 1044909887589253128) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 3490139) (lf 9003002015344788996178) (lf 5301985295)) (node (lf 63225878437907) (lf 136349911810076) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 945860936248999974) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 1098997064119549964) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910035) (lf 13087408144) (lf 1677910035) (lf 1677910035)) (node (lf 136902151184567) (lf 12482723892) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832738461) (lf 108864469827654) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050675347548) (lf 9002956945263654748180) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14698127515) (lf 13691543628) (lf 14698127515) (lf 14698127515)) (node (lf 125907840311429) (lf 117661435084876) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257831) (lf 7969660047360073564168) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 1044956066809085994) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 909834884116725828) (lf 11208417415)) (node (lf 127005875364007) (lf 10200973336) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618231379) (lf 97862910623756) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896979) (lf 882796790993436684) (lf 7986896979) (lf 7986896979))) (node (node (lf 1224996691971784712) (lf 3211625) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7852171315) (lf 117653515960360) (lf 7852171315) (lf 7852171315)) (node (lf 12691900403601495457816) (lf 127556167467050) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 113643749955257345633878072) (lf 747678909252026388) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7896026202252887867526) (lf 89620667334684) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16845856923) (lf 113255335444532) (lf 16845856923) (lf 16845856923)) (node (lf 942181) (lf 972892974609006674) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 6789203551122010554406) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230805) (lf 112163272949836) (lf 121506572230805) (lf 121506572230805)) (node (lf 963883583311200390) (lf 119861129461846) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13282196226605860044840) (lf 1044909887320309768) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293461) (lf 9002893911361545863218) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1044932977333436466) (lf 1138821)) (node (lf 1319055) (lf 79168327188496) (lf 1319055) (lf 1319055)) (node (lf 8634058124478226456770) (lf 9298276018015710412876) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930667) (lf 7748515291257270468616) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1138699) (lf 3293515) (lf 7969939304621831503942) (lf 1138699)) (node (lf 1342104577880973322) (lf 136349643374616) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 64327403610195) (lf 134148203995148) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306045013) (lf 891820483057057804) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013723795) (lf 3309941) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 16643981352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 990896933730746424) (lf 120410684874907) (lf 120410684874907)) (node (lf 9187586568371679461560) (lf 7969822183543728963604) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 119307280507017) (lf 102265520603188) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564855) (lf 9150503894947532996662) (lf 1564855) (lf 1564855)) (node (lf 1597603) (lf 1098999268176199772) (lf 1597603) (lf 1597603)) (node (lf 8658034801) (lf 9002893904764476096550) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 7748542339243313807416) (lf 1409359877)) (node (lf 10805813393) (lf 7527136352371890192400) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285601153036) (lf 105012487602184) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194343) (lf 7969939270536971042824) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3408215) (lf 8560280153176907939914) (lf 9887580933094851559428)) (node (lf 1974447) (lf 1080949679992504348) (lf 1974447) (lf 1974447)) (node (lf 64327672045589) (lf 990896931314827284) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 990902974870536204) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 3359103) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542185) (lf 113261375242286) (lf 35737953542185) (lf 35737953542185)) (node (lf 51132995575837) (lf 1044942872669577284) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846250203) (lf 8560181044298291658772) (lf 16846250203) (lf 16846250203))) (node (node (lf 7969822190145161576584) (lf 918841538581725238) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 680003) (lf 117660629778496) (lf 680003) (lf 680003)) (node (lf 134155989721284) (lf 990866690986311688) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227907) (lf 882806686598234154) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 9003002001051137835064) (lf 4764803079)) (node (lf 1368103) (lf 85772107743256) (lf 1368103) (lf 1368103)) (node (lf 13893165199) (lf 990866691188293640) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200706664) (lf 801722100888010764) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11745222795) (lf 3277149) (lf 8560280160873489334360) (lf 11745222795)) (node (lf 11289920815357093109778) (lf 7896134290838605381660) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1108004270019068102) (lf 1044940128051331110) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9150697582724241866934) (lf 127550597431308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 878307490654584856) (lf 5838659603) (lf 5838659603)) (node (lf 136352328261814) (lf 105558753935412) (lf 136352328261814) (lf 136352328261814)) (node (lf 778331) (lf 945866985240674378) (lf 778331) (lf 778331)) (node (lf 16980599005) (lf 9002983966861419020308) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111115) (lf 1335380) (lf 14698111115) (lf 14698111115)) (node (lf 125357547602052) (lf 138552156323916) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781927) (lf 9002677715489687502856) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 7969822200036403380274) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3178821) (lf 8560235113882099269700) (lf 1122313)) (node (lf 1035923583015338118) (lf 1116976278525083672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63227757748243) (lf 107758515421196) (lf 63227757748243) (lf 63227757748243)) (node (lf 111830139851395719213236274) (lf 127550328487948) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1187977) (lf 3178861) (lf 1187977) (lf 1187977)) (node (lf 7852171285) (lf 918834384642424872) (lf 7852171285) (lf 7852171285)) (node (lf 14564384921) (lf 882810542271004722) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456473) (lf 1044916484390076436) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 31337759285257) (lf 13086654504) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953542813) (lf 131948912214068) (lf 12953542813) (lf 12953542813)) (node (lf 942147) (lf 115461539594322) (lf 942147) (lf 942147)) (node (lf 115457138689183988937637950) (lf 8560090982201348735014) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14832378013) (lf 136352529055828) (lf 14832378013) (lf 14832378013)) (node (lf 1663051) (lf 131956025983066) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 7231925392399170682888) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424537) (lf 8117459203021131530290) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 7453367412465659838520) (lf 1138823)) (node (lf 1564827) (lf 918813493921382416) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 9298122896727891165262) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630630988) (lf 882780301003620360) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033271307) (lf 3408207) (lf 990900776921169990) (lf 5033271307)) (node (lf 1433647) (lf 9150503878454858579992) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 801722101760671764) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 990899676335603724) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161436819) (lf 3424633) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1117004865827602472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 1098979471933300792) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8389615731) (lf 9002839851673342902292) (lf 8389615731) (lf 8389615731))) (node (node (lf 119307817394325) (lf 112163272884276) (lf 119307817394325) (lf 119307817394325)) (node (lf 1441222253865320504) (lf 113262180548666) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7852597349) (lf 1099005865245966440) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 8560235097389424853030) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 106501) (lf 3506479) (lf 909828287046959160) (lf 106501)) (node (lf 1319065) (lf 9664364560) (lf 1319065) (lf 1319065)) (node (lf 14832738501) (lf 882810539452432392) (lf 14832738501) (lf 14832738501)) (node (lf 16040943791) (lf 9002956938666584981512) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797112474236461060) (lf 3178841) (lf 9003056054142271029322) (lf 9887797112474236461060)) (node (lf 1974417) (lf 105563585773596) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215151126) (lf 105013293449236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 972892974139195404) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657349) (lf 3506559) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279119913) (lf 138550143057966) (lf 66524279119913) (lf 66524279119913)) (node (lf 12839352759550854397980) (lf 1098986069003329604) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2072701) (lf 8117477200926966628372) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 1135007172595253302) (lf 3959660571) (lf 3959660571)) (node (lf 1728707) (lf 138551351017536) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 6124985639985762959368) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 1044936275599491114) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 7453376426261984362564) (lf 4765048839)) (node (lf 30239724199943) (lf 819738698689347608) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695949) (lf 1098983321566609416) (lf 1695949) (lf 1695949)) (node (lf 17248952553) (lf 945837291111350284) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892968591) (lf 3514795) (lf 9003056061838852423768) (lf 13892968591)) (node (lf 1089973376620322978) (lf 11677319208) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108003719927611542) (lf 105015306240042) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528306077753) (lf 6567788569145960087572) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893319) (lf 963877532842246168) (lf 10268893319) (lf 10268893319)) (node (lf 136352328261784) (lf 688180) (lf 136352328261784) (lf 136352328261784)) (node (lf 2105565) (lf 990902975072010314) (lf 2105565) (lf 2105565)) (node (lf 16980549853) (lf 1044916484659019796) (lf 16980549853) (lf 16980549853))) (node (node (lf 15944730714125) (lf 14631329882) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504854511682) (lf 131955220676686) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642343) (lf 7748380183268449107976) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440913) (lf 9002839868166017318962) (lf 3440913) (lf 3440913)))) (node (node (node (lf 79790579942186610048679940) (lf 3293509) (lf 8560262135479863541828) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 9150404799263056248856) (lf 2751782921) (lf 2751782921)) (node (lf 102158438002440724053245970) (lf 111057050353676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 1044932977064558604) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 3342701) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 102260219002920) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 990896933328093234) (lf 1794139) (lf 1794139)) (node (lf 141303956283609) (lf 7305712375291212873748) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48930482233353) (lf 548904) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581213) (lf 7527109351664846848054) (lf 1581213) (lf 1581213)) (node (lf 1990885) (lf 1044953873624399960) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 7453313359374526644262) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 1135043458626453624) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 138554572243056) (lf 50033081278475) (lf 50033081278475)) (node (lf 136355549880550) (lf 8117369107938839773192) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375389) (lf 8560199075189475590194) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 9002956961756329164850) (lf 90119)) (node (lf 778267) (lf 7526956208386795044880) (lf 778267) (lf 778267)) (node (lf 99740291233317385788735498) (lf 981896874993287244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 7748461248061741924360) (lf 7315742795) (lf 7315742795))) (node (node (lf 84122371432583) (lf 3260743) (lf 9003002007648207601732) (lf 84122371432583)) (node (lf 3825541129) (lf 9150449835259330035736) (lf 3825541129) (lf 3825541129)) (node (lf 1089990970954113218) (lf 120959097602060) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 909828284765110284) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570256915) (lf 3457393) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957911) (lf 1116998268757737512) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 1098976173398679602) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185305) (lf 8560090972305744085012) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 84628054252196339615170568) (lf 136352529055784) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564735) (lf 112162400469046) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1098997069152944216) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 828753598149492774) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335435) (lf 3326247) (lf 882806689282687032) (lf 1335435)) (node (lf 2214830105) (lf 918813493921480720) (lf 2214830105) (lf 2214830105)) (node (lf 59929625469003) (lf 127556167467103) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211051) (lf 891787500258377736) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624270987) (lf 3162451) (lf 8560235117180634153034) (lf 13624270987)) (node (lf 11745419407) (lf 927827290380107804) (lf 11745419407) (lf 11745419407)) (node (lf 64327672078421) (lf 882786897200971796) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104933028069) (lf 945864778902454284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136309) (lf 138546787287080) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398294605) (lf 909834883244310596) (lf 51133398294605) (lf 51133398294605)) (node (lf 8255135803) (lf 8560172037099036901396) (lf 8255135803) (lf 8255135803))) (node (node (lf 119307817394313) (lf 138549404860468) (lf 119307817394313) (lf 119307817394313)) (node (lf 2105537) (lf 136351925076026) (lf 2105537) (lf 2105537)) (node (lf 893029) (lf 747672307484426248) (lf 893029) (lf 893029)) (node (lf 2105585) (lf 1044926380263669798) (lf 2105585) (lf 2105585)))) (node (node (node (lf 10000343173) (lf 3309875) (lf 9002956965054864048184) (lf 10000343173)) (node (lf 3557105669) (lf 138548129792016) (lf 3557105669) (lf 3557105669)) (node (lf 12322848423038629232654) (lf 945860934235734024) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974385) (lf 8560280116893024223240) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 3359067) (lf 9002984000946279481426) (lf 5301739535)) (node (lf 32439150206995) (lf 117658213859356) (lf 32439150206995) (lf 32439150206995)) (node (lf 119311441748119) (lf 882810541465698342) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 990910671452045324) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771907383428) (lf 89619861766160) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279021593) (lf 100061195714612) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053766861) (lf 990900776048754758) (lf 139103053766861) (lf 139103053766861)) (node (lf 14020102025499227619436) (lf 8117513229723985657876) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537361555) (lf 12885450816) (lf 10537361555) (lf 10537361555)) (node (lf 11953940561512599404548) (lf 9298276011418640646208) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040927463) (lf 7305577260705321746440) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 107759387836458) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 7969903274725300846660) (lf 13355786375)) (node (lf 10847144907794660253702) (lf 95667712540696) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1679505) (lf 91265840758796) (lf 1679505) (lf 1679505)) (node (lf 7986913395) (lf 1098959680723648524) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035172900632860393480) (lf 3309923) (lf 1099005860212736104) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 426024) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426865689) (lf 111063492804650) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950812216) (lf 7969741118750436147220) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159239) (lf 864780749122306076) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532957843482) (lf 16912449588) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140752254075040) (lf 1098989372571549770) (lf 140752254075040) (lf 140752254075040)) (node (lf 1056863) (lf 882796790993469478) (lf 1056863) (lf 1056863))) (node (node (lf 10478164980977407000588) (lf 16644595832) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127008023109831) (lf 16107044948) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820840) (lf 9002758780282980319240) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178773) (lf 8117450195821876772914) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548883) (lf 3490079) (lf 8560280139982768406578) (lf 548883)) (node (lf 86441664369572614215221262) (lf 85771570872336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 9150548943038434689100) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 828737105475076104) (lf 16040943819) (lf 16040943819))) (node (node (lf 83572078723204) (lf 3195211) (lf 7748542346939895201862) (lf 83572078723204)) (node (lf 10920940896786378440712) (lf 117657945423896) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8929206034056095482002) (lf 12818677772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159669) (lf 1044936275599491084) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10403094675) (lf 3539315) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 14362001448) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 972878680487878712) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812360920) (lf 7305739396888977145876) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 101715094462613) (lf 100066497314868) (lf 101715094462613) (lf 101715094462613)) (node (lf 516143) (lf 136351656640566) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 120959097733212) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 7969876236634862157862) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 8560181064089500958776) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 102264245534736) (lf 4362346521) (lf 4362346521)) (node (lf 51132458639373) (lf 860268901815189512) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960527) (lf 8560199052099731406856) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944059559941) (lf 3293523) (lf 8560262138778398425162) (lf 15944059559941)) (node (lf 1071961176664227982) (lf 864776894657495068) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 945837291984273428) (lf 64327403610133) (lf 64327403610133)) (node (lf 136355885498596) (lf 1098987168514752524) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 83417800140907063963435012) (lf 3441021) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772715033) (lf 95663149187118) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398229021) (lf 990899682979577924) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980598971) (lf 7748524305053594992660) (lf 16980598971) (lf 16980598971))) (node (node (lf 7969714099905612644488) (lf 878307492667850806) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 565315) (lf 112163071557696) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 891787497707765768) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 882803388063301674) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3408183) (lf 9002983986652628320312) (lf 1105927)) (node (lf 160535408869380) (lf 963849490866536464) (lf 160535408869380) (lf 160535408869380)) (node (lf 16040714443) (lf 972852292678778888) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662171752) (lf 9003056017858387312648) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956875) (lf 3539291) (lf 1044950569519480914) (lf 9731956875)) (node (lf 11289668611578937106450) (lf 138548935098396) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 118211661586583) (lf 972882534013272102) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 1044956066809085964) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 107212584583192) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297241) (lf 102260219002932) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353181) (lf 108858899685446) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025498824900700) (lf 8117540251321749930004) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12550627475) (lf 13691805772) (lf 12550627475) (lf 12550627475)) (node (lf 125358017388738) (lf 119860458373196) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040911047) (lf 8117233999950018412552) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 127550597431338) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 9002920942854914785348) (lf 13355901063)) (node (lf 127005875298439) (lf 918817891967991832) (lf 127005875298439) (lf 127005875298439)) (node (lf 63227757764691) (lf 105015708942348) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986896947) (lf 1044926379994693644) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971768328) (lf 3260777) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 3825639445) (lf 138546787024936) (lf 3825639445) (lf 3825639445)) (node (lf 1549304248486510616) (lf 134153237332010) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 136905775554793) (lf 9002758786880050085908) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 963877533110681628) (lf 1253401) (lf 1253401)) (node (lf 138001260109979) (lf 981897974504865844) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 990907373118521426) (lf 876647) (lf 876647)) (node (lf 974959) (lf 7231925408891845099558) (lf 974959) (lf 974959))) (node (node (lf 14832345243) (lf 963882483530252364) (lf 14832345243) (lf 14832345243)) (node (lf 1035941177349128326) (lf 131955757547606) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860028456) (lf 74774038790152) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326229) (lf 7453376416366379712562) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 9003056040948131495986) (lf 1204357)) (node (lf 1564833) (lf 819734300642836496) (lf 1564833) (lf 1564833)) (node (lf 8043708269824413548682) (lf 963883575726997582) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722712141) (lf 7969876220142187741192) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1006739467) (lf 3342667) (lf 8117513257211776352326) (lf 1006739467)) (node (lf 1342130966965370923) (lf 138548666662936) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 48933972369429) (lf 860278798225293332) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528305913909) (lf 909834881834975244) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 3342709) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 16912449576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 990893079467360312) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302006923448) (lf 8117396136133673811988) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119309428007063) (lf 105564055535668) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564847) (lf 1116992771199762486) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 1098999263142862940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 891803992932794406) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 73733) (lf 3359023) (lf 7969903268128231079992) (lf 73733)) (node (lf 1319069) (lf 864770298930003984) (lf 1319069) (lf 1319069)) (node (lf 13758980293) (lf 860285394489851912) (lf 13758980293) (lf 13758980293)) (node (lf 16175194319) (lf 8117513223126915891208) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887797105876965343236) (lf 3424599) (lf 990902975944425546) (lf 9887797105876965343236)) (node (lf 16174817455) (lf 1134992876326256668) (lf 16174817455) (lf 16174817455)) (node (lf 64327135043605) (lf 990873288258060308) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147507) (lf 1044946171204288524) (lf 8121147507) (lf 8121147507))) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953542169) (lf 11677630510) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718556701) (lf 107764958199876) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 9002902902068126203924) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161560200) (lf 100066497560630) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1614019) (lf 119859653066816) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1044909887320064008) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 909828284765110314) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 1044936275868319800) (lf 4764852231)) (node (lf 30239724216359) (lf 7526974227183351070744) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040714383) (lf 1044940126038065160) (lf 16040714383) (lf 16040714383)) (node (lf 16175194345) (lf 828743699054886924) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706443) (lf 3293533) (lf 990910672525819992) (lf 13892706443)) (node (lf 11289920815357227327506) (lf 8043708243428550230044) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 972895731106496662) (lf 105014501408806) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2039929) (lf 1099005860212703244) (lf 2039929) (lf 2039929))) (node (node (lf 3691175943) (lf 10939990040) (lf 3691175943) (lf 3691175943)) (node (lf 1116998273120780440) (lf 1116998268757737524) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778327) (lf 945866978798223434) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 8560280123490093989908) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 688195) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878448541828) (lf 13825114190) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 747672307753074696) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 8117396152626348228658) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 945863681135755332) (lf 13745036271623)) (node (lf 1035927981061849222) (lf 7084369463003828371480) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026183699) (lf 108864469516300) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577896691) (lf 828760191729549324) (lf 16577896691) (lf 16577896691))) (node (node (lf 1319057) (lf 3244397) (lf 1319057) (lf 1319057)) (node (lf 11363716797751741530132) (lf 100061195714600) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 136903762043033) (lf 882803389875388466) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456441) (lf 1098959680723828756) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 48929945329673) (lf 107214597963816) (lf 48929945329673) (lf 48929945329673)) (node (lf 1532061) (lf 138546787287092) (lf 1532061) (lf 1532061)) (node (lf 13060808272824844976194) (lf 115455969452114) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105595) (lf 801732000385220646) (lf 2105595) (lf 2105595))) (node (node (lf 14832345237) (lf 138551552344148) (lf 14832345237) (lf 14832345237)) (node (lf 50033081294923) (lf 136354072559706) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465828) (lf 7453286321284087955464) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473689) (lf 9002902918560800620594) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 7748515317645549535288) (lf 1204359)) (node (lf 1237135) (lf 79170474672144) (lf 1237135) (lf 1237135)) (node (lf 1679437) (lf 9298276037806919712880) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408036) (lf 9002893888271801679880) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885804043) (lf 3440975) (lf 9003002008747719229510) (lf 2885804043)) (node (lf 25841409253391) (lf 1080947480969510936) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 801722103908155412) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389300) (lf 1044942872669356044) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1135019264605519912) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241050) (lf 1098983324787834936) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8389615723) (lf 7453367392674450538516) (lf 8389615723) (lf 8389615723))) (node (node (lf 101715094446217) (lf 113260637044788) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664705568800) (lf 12482936890) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 1099005860212703327) (lf 7047258181) (lf 7047258181)) (node (lf 2105597) (lf 9002956955159259398182) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4630618117) (lf 3162419) (lf 9002920936257845018680) (lf 4630618117)) (node (lf 1319057) (lf 117657408552976) (lf 1319057) (lf 1319057)) (node (lf 120960038027460) (lf 882780300131205128) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911055) (lf 8117540244724680163336) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 3211609) (lf 1098989367538319434) (lf 1171471)) (node (lf 131954281660560) (lf 864776895999770652) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215052822) (lf 81371108990996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896983) (lf 990907372917112844) (lf 7986896983) (lf 7986896983))) (node (node (lf 702645114753925252) (lf 3539327) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279119897) (lf 837769590141796404) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839492372788972978204) (lf 909835989198389318) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727732084845) (lf 8560199058696801173524) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107144219) (lf 864793393975787578) (lf 6107144219) (lf 6107144219)) (node (lf 1613893) (lf 8855355995265201438784) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 666607514460258312) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 101162317971498) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79187223900077411688054791) (lf 3440955) (lf 7969885260326791331908) (lf 79187223900077411688054791)) (node (lf 56628540203047) (lf 864774695634141208) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174932173) (lf 1098953083654496264) (lf 16174932173) (lf 16174932173)) (node (lf 17248952553) (lf 972858889278226444) (lf 17248952553) (lf 17248952553))) (node (node (lf 7600842263877932630150) (lf 3162467) (lf 1098997064119713880) (lf 7600842263877932630150)) (node (lf 1089971177395601554) (lf 927837185984806952) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777753) (lf 105015708942378) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 6789149498030877360148) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282175639) (lf 1116999920173121560) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 14362001460) (lf 1531963) (lf 1531963)) (node (lf 1810593) (lf 1044946177043005514) (lf 1810593) (lf 1810593)) (node (lf 1153060609606975708) (lf 9003056024455457079316) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 18143888187405) (lf 16107462768) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027664488512300269574) (lf 136353267253326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129454243881) (lf 7969741112153366380552) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457297) (lf 7305793456577180106802) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9739988966106397196292) (lf 3342661) (lf 972885278900027460) (lf 9739988966106397196292)) (node (lf 7046766631) (lf 102264782405656) (lf 7046766631) (lf 7046766631)) (node (lf 102158438020455122562727954) (lf 115461539381260) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 97863783038988) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 3285391) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 12885426216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 1044940128856637490) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 7453286327881157722132) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 48932092846089) (lf 1597480) (lf 48932092846089) (lf 48932092846089)) (node (lf 2072769) (lf 105565330604086) (lf 2072769) (lf 2072769)) (node (lf 1876163) (lf 1044953867785855064) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 7748461264554416341030) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 5756068777307456864272) (lf 270351) (lf 270351)) (node (lf 99740291233317385855918146) (lf 138555109113976) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136355549880548) (lf 9002812823478508863496) (lf 136355549880548) (lf 136355549880548)) (node (lf 3391773) (lf 9002920932959310135346) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155655) (lf 3408159) (lf 8117540267814424346674) (lf 155655)) (node (lf 188431) (lf 684626313834856464) (lf 188431) (lf 188431)) (node (lf 120410416455883) (lf 1080976068271833164) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742763) (lf 7969822176946659196936) (lf 7315742763) (lf 7315742763))) (node (node (lf 684626317392527492) (lf 3293511) (lf 1044942872938086468) (lf 684626317392527492)) (node (lf 7046897705) (lf 112160387203096) (lf 7046897705) (lf 7046897705)) (node (lf 981902380672499858) (lf 120952655151116) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 945857082320945164) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 3482023) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 13690830888) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 882806686598291512) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956185273) (lf 801722104780570644) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 84628054252200188107210760) (lf 138549404860456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 532543) (lf 12214501430) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 1098997064119607384) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 9002839861568947552294) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3424553) (lf 9002893914660080746552) (lf 1597579)) (node (lf 2214830097) (lf 79170474770448) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688525) (lf 134153237332063) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211047) (lf 9002902895471056437256) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 3195219) (lf 945866979670638666) (lf 13624369291)) (node (lf 16040452263) (lf 85767544438812) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076821) (lf 891794096455729172) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135043461982863588) (lf 990900775847247884) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558569) (lf 819750793317351470) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 945863686705791044) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 882786898073387028) (lf 16980599027) (lf 16980599027))) (node (node (lf 119309428072601) (lf 138551552344116) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953526433) (lf 138550948364346) (lf 12953526433) (lf 12953526433)) (node (lf 7852564549) (lf 801715503818178568) (lf 7852564549) (lf 7852564549)) (node (lf 17248952513) (lf 9003056034351061729318) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 8117540271112959230008) (lf 13221568645)) (node (lf 6778429481) (lf 7896125277042280857616) (lf 6778429481) (lf 6778429481)) (node (lf 12322920488879339945998) (lf 945830694914506760) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 990866692060708872) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723147) (lf 3391835) (lf 8560280157574954451026) (lf 5301723147)) (node (lf 63225878454323) (lf 119857237147676) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804250415303) (lf 882796792805621798) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 1044953867785797644) (lf 16712130743) (lf 16712130743))) (node (node (lf 85772108734596) (lf 819744752043212816) (lf 85772108734596) (lf 85772108734596)) (node (lf 94300641436780481642561560) (lf 1080963973643681844) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 139103053766813) (lf 1044943978019749958) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227619420) (lf 8560235087493820203028) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361547) (lf 13087801408) (lf 10537361547) (lf 10537361547)) (node (lf 11953940565910645915652) (lf 113263388508236) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 7453151213295266594824) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 1044950569250865194) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 8117477227315245695044) (lf 11208351879)) (node (lf 10847144912192706764806) (lf 819738698689445912) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131955221430416) (lf 12818137100) (lf 131955221430416) (lf 131955221430416)) (node (lf 7852679251) (lf 801731996492808204) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224988445433233416) (lf 3342691) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864371) (lf 112155286732840) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549304248486510676) (lf 118760074313770) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 113643491687329514818043960) (lf 8117315071340380995604) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429642887) (lf 10940022812) (lf 14429642887) (lf 14429642887)) (node (lf 12550824091) (lf 112155823800372) (lf 12550824091) (lf 12550824091)) (node (lf 843877) (lf 1098989367538212938) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 1044926379994726438) (lf 1007735) (lf 1007735))) (node (node (lf 10478164982626875768844) (lf 16912449603) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 118211393151111) (lf 16643981396) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282160193960349040680) (lf 828737101985300488) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195157) (lf 8560172053591711318066) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 9518817189505810874372) (lf 3522847) (lf 990889781804892210) (lf 9518817189505810874372)) (node (lf 1319067) (lf 702640712344371216) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 9298122895628379537484) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 9002839845076273135624) (lf 16846250187) (lf 16846250187))) (node (node (lf 83572548509830) (lf 3244363) (lf 8117477228414757322822) (lf 83572548509830)) (node (lf 32438747488267) (lf 119856968712216) (lf 32438747488267) (lf 32438747488267)) (node (lf 51133264076883) (lf 7248535564) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867093) (lf 101162317971468) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 3178869) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 14630469672) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139035) (lf 972882535221231672) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812360888) (lf 7453313349478921994260) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119307280507029) (lf 100060054863924) (lf 119307280507029) (lf 119307280507029)) (node (lf 1581247) (lf 138550679928886) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 120953527591004) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 8560172046994641551398) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3195179) (lf 891813888537444408) (lf 1089541)) (node (lf 4362346513) (lf 837748701165731856) (lf 4362346513) (lf 4362346513)) (node (lf 59928551661581) (lf 666607518017028104) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 909801898767892488) (lf 7449731119) (lf 7449731119))) (node (node (lf 42332338626565) (lf 3342675) (lf 972888577434910794) (lf 42332338626565)) (node (lf 1581231) (lf 10469408796) (lf 1581231) (lf 1581231)) (node (lf 64327672045637) (lf 972882532805312532) (lf 64327672045637) (lf 64327672045637)) (node (lf 138554908754148) (lf 945866977925742604) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279136297) (lf 105564793733166) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 990899676537126980) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 7969885233938512265236) (lf 16846315739) (lf 16846315739))) (node (node (lf 7969822190145161576596) (lf 12215148598) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 581699) (lf 113262583201856) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 909801896485683208) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 1044932977064558634) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 8560280143281303289912) (lf 1543577607)) (node (lf 1315106070263562244) (lf 1080943082922999824) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 13893197967) (lf 990866690986729480) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200723052) (lf 1098953083654602760) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956871) (lf 3178845) (lf 9003056058540317540434) (lf 9731956871)) (node (lf 11289920815357227335731) (lf 7896125283639350624284) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 135804116164759) (lf 990896932522786854) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 120953527566348) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 107212584681496) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184537) (lf 12885426228) (lf 136902151184537) (lf 136902151184537)) (node (lf 139103053652125) (lf 1098987173548294214) (lf 139103053652125) (lf 139103053652125)) (node (lf 139105067245789) (lf 8560262109091584475156) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 13825761358) (lf 14698111123) (lf 14698111123)) (node (lf 112163408068740) (lf 131955086458956) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040911015) (lf 8559955857719852957704) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 1099005860212703274) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 7969939303522319876164) (lf 13356032135)) (node (lf 819750800901554310) (lf 83568521281560) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 47834460741651) (lf 101161445556236) (lf 47834460741651) (lf 47834460741651)) (node (lf 8255332403) (lf 1098969576328445964) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187983) (lf 3309929) (lf 1187983) (lf 1187983)) (node (lf 7852204085) (lf 864791188308672552) (lf 7852204085) (lf 7852204085)) (node (lf 1549304248486494232) (lf 860288695843356722) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 136905775554777) (lf 801722100888190996) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13745439023113) (lf 10939170856) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998078618) (lf 117653516222516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942183) (lf 1044950575089516626) (lf 942183) (lf 942183)) (node (lf 974943) (lf 7748434242956652068902) (lf 974943) (lf 974943))) (node (node (lf 10805813397) (lf 981896882039767116) (lf 10805813397) (lf 10805813397)) (node (lf 1035945575395639430) (lf 136353804124246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 1098953083654062088) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375385) (lf 7748524321546269409330) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1098976173398786098) (lf 1335429)) (node (lf 1269911) (lf 864770297587630096) (lf 1269911) (lf 1269911)) (node (lf 8634004080183119200394) (lf 981897974504915022) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930661) (lf 8117450172732132589576) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1812045835) (lf 3391821) (lf 9002956972751445442630) (lf 1812045835)) (node (lf 1342130966160039946) (lf 918817892505059352) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 51132995625029) (lf 747678908379611156) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329300565) (lf 945863679390810124) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 963882476215304232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 1044940129259290680) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854496202495295672) (lf 8560117993903508357140) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88520954912905) (lf 1335348) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 105565599039546) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 127556167499880) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 7748542329347709157414) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630585349) (lf 3408175) (lf 8117477220718175928376) (lf 4630585349)) (node (lf 10805780625) (lf 112159850332176) (lf 10805780625) (lf 10805780625)) (node (lf 14832738507) (lf 828737102455177224) (lf 14832738507) (lf 14832738507)) (node (lf 16175194287) (lf 8560235080896750436360) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797112474236461066) (lf 3473751) (lf 9003002010946742485066) (lf 9887797112474236461066)) (node (lf 1581201) (lf 100066027552796) (lf 1581201) (lf 1581201)) (node (lf 1761367) (lf 1044940126843371540) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 111057922768908) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980840616371656237060) (lf 3408255) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524816023605) (lf 117659421818926) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718491165) (lf 107759388057668) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846119099) (lf 7748542319452104507412) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 981891933365026870) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 131954281152576) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 74774038544392) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 972878680487821354) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617434119) (lf 3211577) (lf 9003056044246666379320) (lf 2617434119)) (node (lf 25841275035655) (lf 8855139800492854706200) (lf 25841275035655) (lf 25841275035655)) (node (lf 131405532717255) (lf 105012488142856) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194345) (lf 882786895388639244) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222791) (lf 3342685) (lf 9003002018643323879512) (lf 11745222791)) (node (lf 133603213631667) (lf 1080949679992766492) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108004270019068054) (lf 1098983323579875366) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 66528440295513) (lf 134148204101644) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5838921751) (lf 13087473688) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475160) (lf 13690830900) (lf 136351858475160) (lf 136351858475160)) (node (lf 778319) (lf 972888576562495562) (lf 778319) (lf 778319)) (node (lf 17249050869) (lf 990873289130475540) (lf 17249050869) (lf 17249050869))) (node (node (lf 8043618171440365453450) (lf 1597524) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 117661569302606) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 6789149491433807593480) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 8560118010396182773810) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271621) (lf 3227973) (lf 9002956971651933814852) (lf 13745036271621)) (node (lf 8486322024707295297670) (lf 100065759117336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 108858027065356) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 882803388063301644) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 3260781) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1116992771199516712) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 891817741525762098) (lf 16711884953) (lf 16711884953)) (node (lf 136905775325369) (lf 6789203541226405904404) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48932092846101) (lf 105564055535656) (lf 48932092846101) (lf 48932092846101)) (node (lf 2072763) (lf 1080983764853276724) (lf 2072763) (lf 2072763)) (node (lf 1892581) (lf 990910678095855704) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 9002812839971183280166) (lf 2105591) (lf 2105591))) (node (node (lf 990879889489084564) (lf 981902379597906006) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 58829174317131) (lf 138553095848026) (lf 58829174317131) (lf 58829174317131)) (node (lf 131957033582820) (lf 7748434226463977652232) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490073) (lf 7748542335944778924082) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 7969876246530466807864) (lf 1335431)) (node (lf 1564823) (lf 1116971880478474256) (lf 1564823) (lf 1564823)) (node (lf 51132458688581) (lf 12818571276) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429734148749317144652) (lf 7969885227341442498568) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5033287691) (lf 3457359) (lf 9003056051943247773766) (lf 5033287691)) (node (lf 61026049810471) (lf 85765396955164) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 828743699524943892) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434528969722038816768052) (lf 107759387836428) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29139004465171) (lf 3506553) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953558581) (lf 117653516222504) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126020867820175514) (lf 1098979471933562936) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8389615707) (lf 7748515297854340235284) (lf 8389615707) (lf 8389615707))) (node (node (lf 119307280490633) (lf 10939433012) (lf 119307280490633) (lf 119307280490633)) (node (lf 1441222253865320480) (lf 117660227125306) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 860261) (lf 134153237332076) (lf 860261) (lf 860261)) (node (lf 17249018097) (lf 8560262118987189125158) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 172037) (lf 3195187) (lf 7969939296925250109496) (lf 172037)) (node (lf 1581217) (lf 119856431841296) (lf 1581217) (lf 1581217)) (node (lf 1695823) (lf 891817738707189768) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 8560262102494514708488) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973579) (lf 3277145) (lf 8117540285406610391122) (lf 1140973579)) (node (lf 1466419) (lf 112160655638556) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 105014500868134) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 1044950569250865164) (lf 7986667575) (lf 7986667575))) (node (node (lf 702645114753925252) (lf 878285499884830736) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953443865) (lf 864791188308672564) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853197) (lf 909835982755938374) (lf 14832853197) (lf 14832853197)) (node (lf 70926889558125) (lf 909808495837659156) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959644179) (lf 13087752250) (lf 3959644179) (lf 3959644179)) (node (lf 55531042086981) (lf 9150503900445091135552) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 6567707497755597504520) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 1098979471933243434) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 891820485607211076) (lf 9597689991)) (node (lf 56628003266567) (lf 10200875032) (lf 56628003266567) (lf 56628003266567)) (node (lf 1974479) (lf 105013292728332) (lf 1974479) (lf 1974479)) (node (lf 1974505) (lf 990873288056143884) (lf 1974505) (lf 1974505))) (node (node (lf 1187857) (lf 3195235) (lf 1044956067077619804) (lf 1187857)) (node (lf 1089973376418857106) (lf 100059182432296) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526426882133) (lf 107764957872170) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 7231871355800711905300) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429659287) (lf 89620667072540) (lf 14429659287) (lf 14429659287)) (node (lf 67623924949035) (lf 14630469684) (lf 67623924949035) (lf 67623924949035)) (node (lf 17248788641) (lf 1044946171204460618) (lf 17248788641) (lf 17248788641)) (node (lf 1056891) (lf 1098959680724369428) (lf 1056891) (lf 1056891))) (node (node (lf 51129237020685) (lf 16107044931) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 138552290541646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454227497) (lf 8117315064743311228936) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490065) (lf 7453367409167124955186) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740061023700435124228) (lf 3162439) (lf 9002983993249698086980) (lf 9740061023700435124228)) (node (lf 31338833174537) (lf 105563317338136) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222074355730) (lf 115455096930316) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 1098976173398310924) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422740499) (lf 3375473) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 918839882200645672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694811) (lf 105015306715186) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905641238745) (lf 7748434233061047418900) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84626873552489231146975240) (lf 117658683621416) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980123805) (lf 7527136373262611120182) (lf 16980123805) (lf 16980123805)) (node (lf 1876131) (lf 118760074477656) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 7969822193439333613606) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 684626311687372816) (lf 778273) (lf 778273)) (node (lf 99739700883462732043010058) (lf 927853679062138956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 7231952413996934955016) (lf 1925227) (lf 1925227)) (node (lf 3473693) (lf 7969939293626715226162) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p38783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb440e882d053210241ae8f7f05c209f417b826700b640ac1f784cd09960c628c5c3bd22e9461e3da88f50c3d45de8978872a2eb03c42ec85b2804f009c825514d807a3a221e7c57d0aee0fb2013c7b901e217642d98027079d22ae2ba87bd91e6248c46e43cf8bb203c42d9904d0b2e40d4744803b079e3dfc204882d0f5a20448b6918505d63f4a204c7b91f6e181c049801b0afe15dc14b829b04e50f3e3dc8e8900763edc30385d901e216cc00d80130b2e15f42bb85bb04fa093440887ad11ba15d41d7902b07da10241e747b981e241342cb857f0afa15e48ba914d0f7a407c023904b005a461c789803f231646347bf85bb22ee204440b87ad0f7223744889189208e22ac1d886050ae94636078904d22ea15fc2be914d0f7a407c023802d2316461c789803f2096165c2bc857704e63edc14d860704a2204440b87ad0f7220b448882972312028c82388aba06a10e4455518b8cce19a481f811b1fa546263a084b30d4122ae4558418a30f3edc078904d22ea15fc2be914d0f7a407c023802d021e3f4c33480f70b2e412c8c388110f5a20f416882f7022240fc46e83b30aee181c2ba85bb04ea3dfa8c3ce89230b00ec1285183887615428abc6050c3d45362bf857d05e60bac7898fd3008a043c01647bda2ae1074078904d0afa15e48c188110f5a22943de80451d123c4c211842d096a40d4823914d08311ef68c188190f7a21ec02183ad22ea03c482685970afe15f401691851e2612d41e3518590321ef443d83ad01e241342cb8111207e12741e351838086165c128515780860eb4078904d23060114789915710f61ef440c9150a307010c8ba80f1209a165c2bf857d005a460c43d87bd1032010c128915105d63c4c0878fd2a3070eb48ab83c91e261274088903ea303181c30f5179846206ba8bad17500763a228bad17522f145fe1e2862122fb21dc8bdc91711e945e60318f7f22ef165c13e824ca2eb007402680652056412c40887ad11ba20740318f7f0b720ebc078904d0b2e15fc2bd827d04ce0bdc7db86070aea19a416e8fd281e3412c8ba91770b62407c02183ad2096165c2bf857d0aee343c128824d04fa0a247bf8e0700c609cc7db829b054a181c0788f1305d23f4c8bc802d023640fc24f83c710e61eb4744882d01320a5a8bcc607075a165c2bf857b002a0b7c744835d085e026414c83c522c3458441640f18afe15f402280f0a2ef16c480f8043075a412c2cb9173078a412c049801b0b62407c02185970afe15dc439887b0f5a1ef44168819049a09f47bf82730536448c7db517590321ef443d85b1203e010c1d68597078a45ce2178e88a2e310fc225902b0b72014c1ef40f1805a44ec0cb80f1011122ae45584b30942411c282903e915722ac488914d0d421d04823516f8f722444350516d8b5e41242cb857f0afa15ec2bb8d0f22a20934789828904fa01240878e071efe0b7c16e8063061a09cc1b3802d01a6088c0f78197027945ae01d904d0b2e15fc2bd83ad077a10bc2d9916d22d645441288fd31e26043c16f835d1f6e02643038299105a1eb443988f307921a64310516d885e0eb42cb857d0af6204440c87ad0f7a222c43d83c922ae12bc24e8f13208e40fc088848b09f6141481a809b0c0a100a8b5c5970b5a41341758250a2d31b440b48316a2cf03cc04551658a0a122a8b1c88b22c3248c439515fa056112c1f64027a09618141d885b1209a165c2bd8093004e008c0098e8908520f3c21d90470e8244f447987ad1116100c27d84fd091640fa8aec01b0026022a8adc88b124620428acc1970316088a8abc5a7008212d41e451558d061cdc16f5153894203f409a51518b520bcc128514f8da205a426b514d89f6141481f83b30cce03f423e514b902e1fa647e87e8a293222c49187cea28f1bb437c8788a28b053c35c81870dd2051e3fb88db123d0506395851c8123051c00a8140811f0244008808ea28717cc8a0c6f30e0a1e2289fc5cb061201ac13a513d8c0a1094310513b821a042c11151398bd244b6896881ca1f7190422c4825848643ea3e0c7c1104944de411888791b2221a88ad115105944d63b98651126644ce49a88fea263248c44543d5876a0f52897c7ad10fd44b649188e8a21f0ed4887512b924620b2894c3b5079d449e1d0835aa24b0004891c607052d44860af8222a23f1ee445548eb8b720f7a3d8c7b111d522062f4856f0d35210e3dc8842907f1ec4440481f903e249441f511d8802446e4498830a233188488bc88b222b248c47951138f1e1942888c925103d443e2d883d4a21b197c2fb510b821e0512449c7bd112520be40f8925105d44261da83d2a20f248c40e5105822205123eec9070fb9440e0b28161005944060ad815900592e0e06180ea960b01bc13a439f870e0e7a358c10f05b91aae358857b0d552bde5828337063e0ccc57b4b05a2022e0c1908b04a2030c9419d8aeea1ff43fc880833d064a29d2880d0ff17060c8c54250ff866e0c7c19a8a7aa1fb43f424784a3203943f680f8497207d43ee087867b05b943e687c9021084640da87cc427085a406a87bc23102ba06ca87ac1c703961062879d0f3207610bc80d50f38852108c81250f1895e125c82250ef821e00b42c782dea1db019c0358222a1d712442518f44a1d30eb425583c2a1cf00d401f803b1b45) (ReplayFast.packedGroup 6 0x21fa1e8c3b507a149562d79108a4a7012489442ad872a0ab21e6c3b50799106e1dc841a882b0ee420a44138772104a358c2430d610c561c9831486330e4c18c431b87260c6a242c3bb09090dbe1c8836e84eb090413a4271848209c213bc24104ed0b6612182d885bb090c16e448d87761232243c3bb090d09be120826e87df0edc1f7431387260c4a18bc393062d0b8612182e085b7090c16d42df84860b7a1f8c3b707e10fb61db83ec87d30edc1f443eb876e0faa20bc3b9082d10661dc841889170eec24550f5877243d2908c34d2469164e2c9921091eb090c47a5169872645a289fc241227d4946024910ea49f24ac4948746a49b16b4354524b83ea02423f9c91d0fe509ce2ea8272900f201c10652499dca3bb47d0cfa109563e4a923c1e90445491602083c6a487160c3544827923a209a90cc15f243206b2920c8531173236c45c484f923a213a90ac69f078e21ec4894f8b9f16485291fc7eb122548f62e985cb0e1d48ee0e9814085571e241558222a473035c069802c878f0eb41e352378b0a00848c8523587261b1c0ae8316a46748cc24984ad09523c7a919d2330942127479052339e8612d483751f9a46647e452f832915e147e619f91f8a46729fc5be832d15f912261dd84889dcb48cc7c684b51dc948ce25684a91dbd3e2e9198ee3096a3e2a919c4a1093a3b7a918c229245f06ec0f0522d894241c2401c871100548ae0e1872508d61402914c23703550f4e02383d2a44f172c2fc4aef8c6618c42ca4a7587260574189491b923a246a52dca7515de29741958a5a95df0d0c1988aee94eb0d14197834114e948962e585f4a447018c02280869d7310842178eb8a4433ca483f849520ed487e7618e65092a3b2a90ecf59210a127c865521b8eee1df43ae51c9875a010409991c9078d12263428488a4332c1490192178d9a136290aceed1f3a127c7c9448982361222909ca9300f2290a908c585004209d2907c20f042e06aa906c607013215d414b88e71067218c419520b8222122a904c0190042021a903d2012405481600e8086a407018c13a52018ba6173c3c451ff892a127c70a51fd8776044424451658f3645928fdc3bb091147e653b832714fd47de2dc80530bd202048fac8ef0f9723643e551f3846e06ca8f8c045033e02328f7c31902ba059404651ed876e17241f651338482172c1384835a26620d28f5c0c3054544763c686910e8d3b3e5a48e9a9d6716742f44e9f8c7e18ec2ca43c3875a0f0a74dc09905312d565aa8e9f1d3610847674e9f96aa3acc20f8e9ea1ff16741e34eb7813210a488e4eb3884a2d5274ac44d08352d5675b8eb308563a525a4d12b0f9d29ce87f8a7316aa2cfc1a18b4896ab0ca41988b5494e743fc5398a67065629a28f4c77d0eea1c528f3c78f0e8d47960af84d6a23b0ec4305911d23b9478e21384232105478601e91daa3bf083c10b81aca3bb028c14c51db8b460f228ecc42f0b46181c1d68099007a0a648b083c890f7236443d51d7841e085c0d951d581fa00fc17984a122a2474e8a581328fd723643f551d18cba195c3c451cf8486056c08982750b060b728e6c3450d3d0dfe38181a101221aac1bf835aa3971d6c35551c990fa1fb643187eca38f38d4724849d1c2d4716215842d1b6d470e8e184b3093638ea8e1ce35094239228e0c5810b061ce2582c5d5160946fe09481e0a37b1e043bf877d04d60c6c10e82ac920324a44958900a3771e441ce51b98b4a181c04c9185052e46de8958810a36b19a425680fb02660b4441e87e4a36746543cc8788a3631bd43838788a35f05d42568132a35b0ab405280db082d46ae0518296907b248c41e51a9850a09ec7bc41b58b52169484541b1836208440da51a78236123217fc38b05fd46960788874a34700dc1e24273848201bc1538272a3430c0c582519f8396071c20a519d90ca466e49a88348ffb24ac3fe519982be06ca8cbd1331131465639487270b29464e3068642a32309041394b0584822c128c7c60f082e104c012872f0b2946362d687010be9462e10180e8a30706f428151758c5619428b8c62b04aa0a8a8b6c15d04720d240d9516b8e4a070c1b151658c621e228afc3910e6e1e221e8c04907a123d6342811b05b922c633a85950d861ab23dec5750f7a1882445c59f049d21fe2e1805b07c120b613d87c7849a1ed603f8409902603c649287c6804f009c82485af203e16b4825916b1d11009e0138e07051200d420490350b2e412c302824d102a1ed447a80f10c421eb62148e8881e3009c7038289006a165c8ba904b049a20543da87d110221eb44458409206a03c48268e890e82411c39d86050762026c2148403017213ec0ec9182903b204443988e9049e0f1c34a85e88e2f1cb43c447138e2e1ddc3894409881215f42bc881d075a0ebc80f902b086a112c20b481d8812009c70385970afa15e48c5901f086a105c144824d10221eb443f91708fdf45ec40a47b9916224d43f744cd85120932204c0271c0e3a240188fb70046006c078904d0b2e15f42bb904b0512181c1268811102a1eb43da88dd11ea024c8238409207e0ecc33385750b72457a204c57d0af64592049c74108621882013c0f1209a15fc2be857b0aee343c3dc801b0046024c013856f0ae2199c334903f1fa6462c80f904b1f6e3a2401d916d1022)) (q (ReplayFast.packedGroup 6 0xd949a4c85b10cd4d1e33d86aca5ef06f429491be8bfb089c3c780b125ed17ee2fd85770bf94b4e31580c30ff61ffc8cd87dd120a4b4a8c5c2270fbe20048c5485382ae1afc106885305fd4bc697880e8a67f4cfc0e782d8a68b0144133533f91ea4cfc16d534381b6119a9a0c123044a0782990d32103c1455616f91550d0a147299fc6830a394cf63be9155062d4cee0b08312a6730c4c36582dea66f080c1b15335858245aa999c2c106c54cc608782d8a65f05a426c532d82be1362995c8550ee54ca61dd83b90a354c9e35f82fea64b007409e47e38fc6228a991d25d01d54856075921503c14c86400885ea63f216c41b52ad83761c8495681e2a63b0684048531ba5561d1a98cc86310bd4c5e3d8880ea62b02d40dcc7d510f9047e08f81b8a6271ec443a5311808a473c016530f808e44a2986c7f310d20e72985c5d107dd4c260ae81aea60f15e42c486aca5b34b6422353058b5a1ab2981c22b00f203aa980c39f03c64bfe400886ca5fb031407452fb8c8a0af297cd2c5078d4bde30c92daa5eb07140e3802ca5e719e48fe52f18fba201244dc8c711354bbe2d886aca5db1884975c7d511f54ba644c8446a5cf1b243c443f587ea4b963178446a5c719fc3c442a18c5e0a82970c5e925bf1ec440952dd8f56204412852db818618ac8d552d9a4ba03a296bc0c301d14b563c182aca5a745d4492828301d54b462d89108a59f1e443a4c39f0e924b3647e8866a59704ec09c802ca59313cc8cc52c784064ad2962c81b10f94b0e8cd87d6a58308740d552bf8e4a0fd428152bd8476159295dc0cb08914ae639b8520837306e40f052b782ba0c5a938c62924e14ad61cf927501d14ace485864ea56323143fd52af8ffa201a956c7492557200c49852a983c6485407452a7842608740d652a582ba0c62951c5cb2543018c8c8529f8da21e2294ec5cb23214a6e0d4808ea53349d41cf5297829e061a94ac791073d4a4e0e5851ea52318a4223528f8baa0fba946c1bd0a5e4a2e38f8502a513031431480eb05121942943c5a5250b4964941c7ef0c414a06103817e8ff3075439b851e8ca704940f0418183021fe4466464d8ca61d8c326527f845249f63cb839ea4f71d243b4864ea4f319d4356527781d649d63ef886ca4e705741a95271818a111a937c7dd01d549b62d685f8a4d7241432852698376078a485c86f1215499e3fb886ca4cb473c0455263837a1c7c930c46b0a01497e3148650a4bb22643eb525b81e6023a915c62f054548862e59202a43303ac3f08650a42b1f743ff5207a23e21e28f7c21d036547ae00a91faa3c721ec40451e19066202a8edc14f0305473e02f8061044546ee3dd8808a35f081c075518ba316078a8d6c20d11c546ae074864f0fc31f8448551a38036021a8c7c5a72429462606280eaa307046c34282dea2ff004400e8144903b169c40e42ab872a0aaa74ac3b91d2945961d6917e9103166c4405151848248628a2c39323dd43fe1209206a1df0ee48d6482d806a20b2874c4e322892e0e9199220927b00cc8d7493b8b424622049c5a1012524e612190ee926f154c91549358852478a499c42f23c124ae01b90fe92531ca48b24925871a47aa491c15d239d24761c391ba922f0eb48ed4911875a468a486c60b2355241e2a9918291d70ebc47548db807e454246cc3b9231d0a861c682a0880b0ec420248cb845e2e0a1edc3af07b50f861d783e086030e2c18042a3871a0a8a200c3b108010bf61c582fc85f70e2c17d436187120d821cec38707390e6e1c3839a87330e1c1cc43c5875a0f12438c04121d10f061d683c087930eb41e4447b876611ea1eec3af07b90f7e1d783de87c70ebc1f14477876611da23fc3b308fd11e61d984788a07154c28144478aae111a3f1c8710fc521be438886e90c321c4430485590e221523fcc8710ff11f8643887e0841b236c106480191b62002450c8db1141218e46d88ca8fbf236c3ef47f791b61fda007c863001d206e431881a8fab218c3ea47cd90c61f323ddc8d90f75235646c88d49183236446047d391b21f4a456c8d911590176483805c920b241c482489f920e227a41cc907107120a648388289093247442448b5923a22d2084c92b021123f64958928918f24ac46348979256225a42dc92b10b5237e49a88de8f7f24d43df48c5926a231244cc9351131216649a8858909724d442548e791fa2442469c8fd11a522fe47e88be91a3245c468488f922e223a3e8c9170fa122f649288bc90af249442b480d924620323d5c9230f55229649188a48ee724f43b948e5926e1dca471c93b0ee5238649c877291bf24cc3b94673921a19ca2bac8e30ae923764708574901f237c2ba480d91ba15d2405c8e70ae920264728574841b20341064805901608323f1c80f04191f0e404820c8f7f201410641098fc6042202ec7c300b9003e3df800e8f771eec00747b78f6e003a3d9c7b3001d1ebe3d7800e8f571eac007436387120d8a1b2c38906c914062a985008977155425d44bf8aaa12fa25ec555097911162ab84448893155c22443ff87620ffa201c3b108050ff61d883fc88fb0ecc23e50eb895643aa1e9c3b507a5480e1209202a4170eec90551a18baa46828eec60b23b9467e1dc919ea34f1a148d352598b4a461292bc065079d45561219154a2d70e248b5487f875e) (q (ReplayFast.packedGroup 6 0xe4c16382c316f5309e9c98c3298430a249f48c2718423484a098d4aa70b4e141e2541380864fa4126881910f624442178c74a5b300dc40c887b122210bc21092d898430ebc1c28035282e308469a941319bd505ea0c94171221506601a9384a82f00d41d79417270a24aaa0bc035282e10bc210824d25b316e402988111032204c89787cb0f6223ac040807f0bce08ac062864725b1505e01a85b900a6505489783e1096e093440c88130f961ec404085e909ca35fc2ac8d8d0962125c65d92f31ae5505601a85b900a60e4c1c787c5102223a4040888b0bd205b419e86d506aa3462613c3851a72353c6138d9f075a010c67694138b72014c303824d10222064409912f101a1f2c3d888eb07c219c4337866d0102179c2f4862926ce1e4c45c88e2a7db2b8c1c9839527da15dc1385411806a0bac4455317a62e17a2a07d2df0bcd5036303880ca81700441ea540987260e3c53954078c161002a02c7ab1022093aa01c581082d4fb69f68ae2a803447c44253ff8b3e4b8444553fd8b520bac1274409881209329fdc59b0db247da9fcc557019608329fbc83f0f5d333e07d82e9199d4fd621f80df0c8a119a9f9c5a91b354fc689788eaa7df22b440c53ed87260e541ea801104dd4fae3dd8818a7d30e4c1ca85d500de09da9f3d3e727d2361436d8d7aa7d31b7c36e8d9aa7cf343c68b86d91a394f961c9839522654f8e01f82ed02e6333a9f0c393072a104c20a8581003609da9efc5a504a21fbc89e53dda5fe07829edc5ad22194f4602185ab27a14f662d783d0a7af026c9eac8190fa602e29e9c0f301114f4697c8250a79f16e41ed53cd80ca0fba9e5c0a30c16100a9e4c5b1277d4f1e04d80b8a78b0ebc2dc880ca7871b64256869ea78310bc1e2469d902e239c34e53bf88760f329dec5ad0dfe1a9c2c185f8a77716bc1e653b987220e4c9dbc11b0d0a0b829dac5af273f011c1ea539b809249529ccccd7016947361ca838f2745211633480fb27320b44422883d0fd6243c8e68132a7330cb4197923f826648fc34f53978cf60b6a9cad2eb017146d604c80b899af1f4440a4cd587260e3c0d0870306a9334e36c8b62999f04cc8a5888a999b1b541aa4ccb8b72331602983e0998700fc099914b049d33062dc8eb2992b13048fe4c63898230c62e483ee967b19c4083847a95d704440a14ae387220e4c1c78ae315d6330416d88f526624e5433d8ccb192a2cfc56f8cd723aa05b419f939695d72b8c3bd83930f0a0e3c59e8cd705d62cfc56f8aeb19860a141a0833f050e30c45b18a6719a61c440cf93a7168a325425a8cc495d70e4c571838f167a335c1758adf0cd22bac1a8835302da318c3858ccd199e067464a803f2369333e66686d5043e085461881ad006a333a65fc8e7102d318e3bd878519a61c3414481a918612cf65718393071e2cf417482e3192a330c1a88353033a30c49cd8af0967b2b8c1c9838f15be2cf42d885ad198a334c1438289198630c41a881a9033a333464a84ab16892cf61c98ae3072a2c9c1c88b3d15d6318c66a8cbf00764964148828f103220543e9917b2732107421783cd19894e661c8838f0c4202e439d81d907054e5e1a88cc2a5f74e741a94aeb8b4a3352571c393071e2b8c9cf835115d6333497d819d192a4ed49cb859f0b524e629dac4ab095a331466b93af8b620f4a9cbc393071e4e7c1a892fb033a32549d7803f02da4e5c9d9c1330fd2205c12853b18cd21a7a9d7c391072603dc07d82d919814bee5758ccd07260e3c9cf835115c61b549cb821f0722085461881ad006a4cc466092fb19a61c0466b85a90cd2333e66793ad8d3e24549d5c81b04a1333e25484a5198a333c2d793a988760f4297dc03507260e3c9cf835102da2b8c36a9397072a167c144888b1032204c3e587b1010617b4920c0df25f52bae1c9838f273e0d440b6831d15c61b549cb84dd03421c2c0d484f5192a334c618803f0b3e0a248fb8aeb0d7e055c9b4924109794e9e2d783d2a73f330c9cf8287050a334c61893a5872a0e3c07993a38cbe0af29d0c67924154e7e9cb8ae495c74e5c1c9838f16c60d4c661832b065e2b8a9cec77b07261e141c7870f0e1a06841a85397a72a33049cb839107260e3c5cb8af9063e330c1a88353273a06741748c94a72b0e441c99394a73b30c49cdc28905d64e66669870119ad4e5e1c88393058233049cac2db266219ec64a82f319ad4e4e1c983952723018c137538f8c56193a9b3c4e326cd4e361c4872111bd4e2e0ab86bf05820c7c17f891d2713212c43252b5845e4ad29c3c04307824e16962824ca5c71a0c97141e38162089c0f153838476057c2b2877709b14b9606592e4a70310bc790537f82be06b29bec0810812093a9bdc1d50e6e14729bcc7a10e214dde06680cf00594dd63d0936aa6e749d41ce537183764dbe3908362a6db1b3c18d536b846a15929b4c6bf02ae0c029b3c14f0d7212ea9b2c84f10b94ab629b92aca6c7216c47253619036202a9afc5ab078d4d76314864e8fff24143ff535ba6b6415436e90e4a6b71b6436f9058a4bf178492f535982d2136a85ac6b90dc9419e5aa893520ce10bc85a53578232045411150afa15e3b24211907ca6ab1c7c29391e6a6a708b43c8833507394d463c8871f0a561d229a7c3910392088a993c157264d4d360248142a697) (ReplayFast.packedGroup 6 0x427c3a084b71eaa0fbc79984b90ab23d3a84fd473213e2f82a37c2eb05de51bc7828f1705be0c0c1ae8ee91de609ec303824d236e3a6aa39c66724b2205c47386a10e8251c62ac8f54a13f199c234914f28de496440888a508f6041c84f546f85d6427e16e8f049c4713742348e2307de12dc8a7947128de392c84f90e4a8e33b546da909f82ea427aa37c0fd28e205d4a378e4ca8e303f484f946b23a7474c92c546b85d20b7480a509f81fa199c23d88af0fda0bcc0994e23a8d6427c711817523a951be333847b27df4fbc46d546b897213742348bc917c213540af8a8b02ea392c7268db5085251ac40c88daa8d712e426984d50f0608740af946b082e2a2c79e81751c5951b624a84931eb951ae4568887087e11641ee83db0832001c2b784fb08fd4d663689358a8d315e42bb844b07da519e00d8416a8cb010c12851198136181421491190801518e01d80351b5551761618393071e09f413d835106a606743808c54965b16ac0218c69165a0b8c636945b19aa321464084a328ba4be697c94618b56010c126545d85860e4c1c7827b06a206746144b2da8b632142d580430586319ca2e8c7d0cf22cb42518c8119aa32546368c7505f209e42e1805b049e099ca2fd11110252cb61c88393168a2d341648b2ca8bb125c0838b2ca8b70e441c781f52899516633c94578a0a482aa1ed4430dc90a3e1478c70903f50f4408824f0ad6159c168881f04c550f6883883d28790a3e04f8c6918be319c07d82e9051e2cb2a2ad295280b1efc4324b2d85860e441c98395168a2d34a028b2c851f03ec17485ab0086127c25884ab096a31f46428c81192219e41478c6d28a71c0c8e5428f85860be413c824f1022441c41e913105a20b342b8856f04c6099c147804d00b631d426083eb090a10fc27d8505080a31e2a28c5ad0cf21bfc356544f84524c02a02c28f0b56010c1d6825504b65012a25c107289551363ad8382a89719c423e544988421814310544782ea0202a22c7030d55510e4378920a8831e54372892110de0e72a1fc795073933362bc8ccca87b098c2b782d0983f441c132409f857e027c2d585a9283924ae2c1857b0bf105de1e4917d0c3d027ea1b8c5f013e31c449582c3008609e4176824f1032205c47387eb27720e4c1c78c8918fa03f424f813302da05dc6408c1f1922199c52d869e983f05b41c9838f0dfe29ca04fcc71286e24ac62f80432772307c63e943b19220bcc04f88daa8770e441c99396a8731c041a9409f8cce128407e83b305860e144088819102e22943f588e708f611f48a981330d3e1a8427186b9029e1c7c29781bd044a1e3437490e9123e0144431820d0f56027c281543787220e4c9985433857617da495c39107264cc462f8c7100860b0c13e94331116206443d892b096a0f1a495c043058609f4445881910f61fac1d693b907220e4c63e8c9101fa127c33d892b02660b84614816d286b005400e93d2a8670e441c982f305b619ec6485431872a0e3c15e542f8c0e024aa16c4fd080550ae3f7861ea8530044a13c577221130ee61d8037006231c261dcc3b007a30a2a12c5b90bcd507ea0f88f8a847018c9f0541f8fa63082161c2c32837118c1ca838f08ca0af2a0cc8310fa646d29f2c03f006a30b2571c67923f50b0e57193e50585505637f85f2a82746941e353ed8132337a9f5c2ef049d4fa68b083c49a631f2c6b042c3a7da0b0c45bc59f0b5634c2161d3ed05862b8a3e1c84f0f85227e44f88b6a7c301140cf8088a5f7053c85a8147828e060a920c6450bcd2e561938b949ae714142424d6180a60202690c6db16c533de36a8a7306aa3422666c5890d51330604c93ea984f05b4666481d802200740a1461587260e3c97d42c385861854a0f881d184e0bac67e4c27a83e4fa41c9839505d633da40ec2eb19e518569f48395071e18546908d310b724e4c61d8053051200d4127881910261f2c3d8807f2482179a404d2df0bc9185616193e9101219a440e86151a96309c1449412984f4fa46a5941b0c0e338a30ac81d0c2a309c02185b90cd20eb40298289282a5064897880d078e0f141ef84af093a10fc1fb8d8d1ae6358428293e08c2b2074334861505124e4ca0d8607186520766cb939318aa32242179259258a2442404c809283e33f2404d41f28451a2e97c824e8c2b010c2dc83ad049e207440c881310f61ec41e383c51982179c345861510190b0e1c88393072a0b0c4049423284a0074170858304e150961c9839504dd508e9f48393072a33cc67bccf719fe09bc0218063186a0a24a10d2d90499507e1c88393072a0b6c16c8583003a09daa0ec391072634e49cb8cf290130e441c98d9b272e33f2161c393072a20246988d97075a4e4c62a8c89085e2444439887d1036496416182710b6a2034622c60719d531060a28c3f87021aba610c099016920266108809272630ea404c809184f4e4c62b48099012181c613480990123104a0d8671187d31069c98c40987f010c1c9839504de09c49c98c3f00361604622912f083221cc28283c508563142a0dc809075a5074407883f187f4fa41c9839504de09c49c9804d0036160461f8c41082e10fc475480980860eb4a0e84210c0a506c1618b7b101150769f48393072a16d42dc827700c630faa0dc42100860944a0bc81916f721ec1e242c38722)))) (q (q (ReplayFast.packedGroup 6 0x522608780c98cf60b7a063c0c701921eaaa43c3810121521621683c8a907043c0a142a181960a82a40c31905b52dee5bd88f8a8ff13a4a3ec8bd10e951ee3cb8629045e49ae935839ca6c71c949b19334a8ef1e5c1cd526ba4d621aaa39d2cd0e8d020e2048082a8df018c046542d80c601140ce93d2a787044424351a78776469a980c2f3049d4b1e1d08354a51f01941f5454d8f3a15349b5521f8a6e02c4113878f258e4c023a4c567078d19be3c8871f0e9105de2d1817685a719bc39082d29c4b01bc9474dc78f3e1c5238bc79b0e2d371698985e69b7f4d5c8fd48ad8b364f0a099c7eb115a04cc271847a9893016c13249078136109ca1647e990b60d8a3dbc2eb05e636fa39fc57108f91806023846928e23714300843b2385180602386011b8a51c420e802f002a1edc33186711bfa241c71884391c9e392439f87cf22560b7c1ae87e8920f18040238dc528e231240ef89069893026c3008047005e1edc2b89471083a02e43e79131080613f448347e9a68a37ba3dbc0470c0237bc02386010f6e38c46e29471083a00bc3f48907887639223f4c0fd03be13f48da847d114a1f3a3dbc0470c023714a38841d005e00441d984391c9e39242d2873f0f9e1f4c8958819049a37bc3038099052e203414d82590b6a487a39fc1df236a37ba300cdc528e2371c2da84a10cce03f4023802f07660bcc2d487b728de49648e988111032205c452880d0fd6239c23d847d0c021814301915312761a8434f8555120e1cfc27186b910c6312447147b78b520bcc07e8047005e0ecca3b87e91c96172c2e48de31c4a016c3db809b086a38ba6e3cdc5020a011c0178dc728ee443472547e98942199c07e88e70fd2447c34f813308f61b54271816d096e51caa3bc5a905e6128433380fd11b6204440c8817114a1fac473847b02661a7c9e184b702da1b54a39c4f91c81371e6e284a10cce03f4a388047005e1684179946f24b2474c4088817114a239c23d893b0d3e138c21d8e3c9b8b51c421d8049008e374ca388dcd0932374402380490cce16a420e8011076610d421d8dc71b9a026c3028741012613f43de88f30b6a3712a38c105079937161d99131114a20342028477087e0f6425b83f11b8951b63958518a8d71a6c30c85e2a7eb4b7c1264105808e0124017801308d216c41e585af0aea041424a84a11e5e51dc8e1521fa3223792797c013005e041424d84a108d23cbc90f85591da13cbe009802f020a3cbc250849b21c612542ac90dc9e5f004c0178105093612542508f2f0b2e4fd4144802f049a20548bd88190fa620448988e23216d07ce0f681f29c47181421484011c463cea85bd0b10ab242da9fac289005e165c1268811225e15e40098417087e4f8c2508495093651a484c91e18ab24272797c0fd0af6165c2bb83b321ca3b54726946b1e5d3cee04d842901693cbe92c881101fa00bc1d98f2f1f4e01443d580991f9d3cbe00891910536333e8dc8fce820b333ca368f5d1e9e1264a3840978766041404b87aa999f333c6e984930932372c2ac8dcc834f069c0ca8222999f15e42cb8ccf23c23cbc7a08289082e093421f8811225e4f8c2258f349e5f15e42cb8f2f09323cec24985591e7107ce0f982229e5f105c144824d102244bc21f93e30932124c2258f2f0ab23cc28f0d3f51ebe12647ab849323c14fd6214860501360a2412688111032205489887d322f6100405a8e23a7ea187a667ce650926126472e85591cbd15d601780150026388c2ba9473199d47862ac8f509b5b20fc1ef4401813618142004ccf8af615e42cb83b31ba2374c6d18667199e49644088819102e44ac45287d311ce1a8439d87411b9a36b46df944b09f610642a88dc703b2026c21480b89b5b0b7c1ae93451b79333e2bd859705d60bbc6df8dc105ba0b7c181835d1b7636f42dd860723c24d122bac5790b2e15dc01780130022333ca39866701fa0ecc179947b1b6e4fbc23d847d096e13ec1f784191b5a36bc2dc860509fa15d46d988e70fd21a848a9873b03b21542a3dd3ef28f6199c07e847b08fa12dc27d83ef0832389471784b909fa39042ac8e46a8f70bcc33380fd28de49644088819102e22943f588e708fa454c35093c3127613ec0ec873b0aa238f29f1c5b900a60f7a9a2c6071d353ab618182749c4f16ec9a24ccf81fa15ec2cb8577005e00540088e271b720a249f18e7f0ce20ba4667824f02da05d440888131d9622943d8847b096e0fbc27c8ead0daa51e62dc85e8a7c703f414493e31d220a2416e82f7060639bc2dd805104ce517c1264e279c4e51cc7275475a2221eba713c01328e603f42bc8bc9085210c47188e490832105ca3484fb087e389c2dc9475097251de2ac8e42a8eb0f6ca008478a8e70a24585440188521002869c30305b93cce30c8be49c4715ec2bc85970aee00bc00a801300220ecc79980fd1c46434c87290db1daa3934a39946b805e005417482ed28d6405482b83031f4e09ec0288fcf19820932a39c0fd005e496440c87eb026a077c2ac90e0a1a703f42cb802f0cce51cc86c82f327de236c23e8819102e13ec3f588e722a61a8449d81d90e76154486954738b2e51ba84fc16d213d51be33380fd05e6475446d816d1022205c45288e708f61a7c84fc4b70daa13e2799cf5b1eba373c730866728de496440b88e70d42) (q (ReplayFast.packedGroup 6 0x51aa67c123299d579626b84d302ce0fb2af1c3bb076e134a05bc32b016d57860ae834d23e54e0639281c30a011d8633c86ac8dd73d449c08e5c8dcf1bac3b086e6aa3355241f483ed26fe0074a8c95df83d60512aeec1cb03ed576e3478746abb3151428f55d78d2a1a4459255d58ece4472adfc4d92b7e134aae9cbfd17d21a545b252bf98261a545b4489ba57e226c1fa52ab8e8e4aac0f055d18d322d8aae1c91b11fa1a44ae1532b8e424caaae7c5590e19573609281e48a8f151c9494147828e1b929b1c55326c5572e011801d01b957260b4831a95af055c25d4ab3ab922b5c55955c9824604945b94ad7824e2b5a9b1c38b26c5571e1a5870eab8b014c66594d700fd570e3a287670dc93126ab28c48a6570e2c35f932b26d157065fc84e517c956fe0b1848aab7b0534a9255bb80220fb2adcc51f0a32073c8fd55b7a4ce256a25ec6b9097956d62a0851eab6744ec0b54083806a020aad8c117044556be8798e8f1d021084742473d8e7a237aad6ce4b1c5a10a46da55ab8b860f8aad4c421122d569e0ea81cd0915569601a84cd00a61ed2ad1c169063156862788714ab3f010c127559d883a119a60fcc1f10214e160219384a24b23cc47d912b103644941264c498b863122acdd0b91da6108c84355999db60bac7765597822e55d2acac2291239564e86c8ec7085e41eaac8c8c710cd563e9ab848aab1b00ec6108cd7049955a63859568ab171c2c2fd47b78f6e374c1748dfca2b7456c20141e7825207960f281f903cd562601f824c83131bac48f87f7030b06240fd8184ab0f08040f04e7d85d639f2ac2c2f3096a523aac1c06b04e956061a7808eaaff15143ae557d83aa0dbaabdc06f232155e6381835aaac701acab1512d8b7652e489685e6aaef0e74a2186e8aaeb0d9c16f55738d324872ab7c77f0ef255baab8cf252a2a3d72ab7c5490eb955b63c686910dc955ae35d814d235955a638185b2aacf1084488482f905e0992ab2c823110e21faab1c30904e955862148446aabf138c94b555d8352064426c555b83ea4daa8d1c01323455566279932c86032464490884b10de0c040fd839caaaf54d48b08932827b44ec09e5555a3ea01fa05dc6db21b902de35d86e8800302ec00080b6aa9f00dcaa7555380ca47b2aa8c43728d1553e03f91a5a34a2442aa6d08b217a108c76b554b82260b72aa4c06507d937166e283c4aa8f04d4aa2c00b0171550e48c86e480f700d403d51d38076474a422c2f110894bee27192fa90a715544294e958c1a3a528b2c5a322c94676117919c965b027c59648dd8b462372a55c03d29554e4e01e93c0a5b3168c96c50ffa72643fa877c39521dd55062549532aa1b045ca86548f8b56523aa6ec59f29b954fe01d824ca9db00fca765493807a524aa9ec59d24891c5e1c88716a90b00f4a4254498b4651229fcc38d27f10fd606583f4a57f070c95f52d7845e4b5a931c52924c545c61c69170aa7716aca9d44cd806a1332713c2831c4d518e0219462a70713cc9c1529584524a52964c23b259124ce1d68932aa77010c1e255398b3a2442a9bc5ab0962523aa9ac099224554ce2d383c6aa63141420c552fa2760512a96c045033e050aa95c06523e14cbe368932eaa5316b437f9226aa4f17142e38788aa4b1aec17f552383961472a90c06d07d5547e10b821103ed5476306841aaa3717341f655198f0e1e0c0b384d92a2f01a4111519d873246744925515895e12d47aa5513aa260bac1748f34aa273bec1798ff4aa23544480a82f31e09544617582e91eb9543e161827d04f2345a03dc27b081201ea596cb2d18e1543610d950ba5c60b7a4adc22d030525664ac895b0b292af6114822f045a27f2556c8d111512a0e5568abd16a6048c5414abd825204945344aad94a22ab40938abcaa1311ac2948f44aa0f0b0417a55058c721652a81c0c50c521122a80c23f0f521592a7fc43729fb029c2868418a91f010ca4754fb8ef21dfc3ae54f98f321c32063c0c5018e1f3c05a54f78cd20b42a7ac4b9167953ce07d82e9239153c61a481aea9df19ec35454ed85da093a39fc4fd0e7e241aa75c4b917c146de46d91b7121953a61d08352a9cf10ec89454e5910e2062a71c30306a534861788d20a9c3128434f54df86060b7400e8eaca9bb0a2412754db997e093aa08c289282153660b681428d17010c34554d78f9a22229bec05126f9535630c869aa9a7043ca59540d8b325032a68c2dd06dd533e9868182a627184c2f14eb3a6263acaa66c35d23b1532e98983c491bb10bc01e83ad0c0e237440687bd0fa221cc8da8535126553261d684af285e45f449954c78cce1a7aa62c023027920b6028882ca98721f43ea8c20a9830e8415e54bf821e04f290ac227242952f68988400a977067404854b98b7601441418264a96f10ec98744cd8b3e1332a5ac59f049952ce0fa8144a96301148b354af85de2d8aa56c19d010d52ae21183c4a953005488454a7833e496a3f1c7e3088d488e0799222a94b44c443983c4a94700f405c94a18faa21f41e251858b3e4612a4fc4fd2895527608782dea8cb16aca3241b9a36a06e448b432996060ca457a549b80b6170c1ef5405a80a0e72874c34521d152662bd9108a92f16c4a4ac0492211524e21183c8a923160c16e548f87924b14a32548d8b121232a45c35d0705) (ReplayFast.packedGroup 6 0x5ba633c8484ac1b161cb0656e78c525ada959c62925655b965ea8be714762f945d88b0b2dc71784a3d568d95ca2c345898a192cbe2bf2abbc5270d1e48729a9c0650115419e8338527147e2fd45878bb517e608bc34783412d19419e5dd8bfb148a2c545fe8bf1045e0d042f086b92aed1fa63c8947326a507ee307841283f307ec0fc87e885ff21a4432884f10b2419c17f45ef8be217bc8ca56e182ba0d6ab60c2a125ca20ee450883aa5671e5c959839a826f16ac24f80fd198504c609b80030261561e5b98b53144e51ec5b554058b9217da957c225255e05cc0b79404a55f0894ac381e102e24abaadec0fd01f63f82a0ac5c5282956d625a93d0a9571674a5553938b464e4a505c22b1415568e39595b4aaf70cc4ade52bb8c5e4aeaaa0c0372a81537601a94dc97271694a9f45478e56151a5bfc6d12b45031e2ea957a812b025406347e38aae1f8a099c0fd02652bce5798b9316fe2efa5c9c32706822e4a5bfc32f16fd2e36b608b8d065e0d045be551ba09209f47bf4b8d971a0c9c5dc445188a2546ab6dc28704f23e7ab51d6a32dc25b6c5df56e186820d1454054c3a9860f12b6fc27d1f0d5b767c0827d209d5b6e19f8a9aadb31714b6bc5af0bed209e4138868adab183420951b7a1ca42e47ad91b71f995b4e2e28642ada32e0c91984ab09223d2a933d26707315b3e0319698ad9b0f2429c96cb91a221dab64d08904fa3e4ab63cedf04fa3c92b62ce6b04fa3a72b61c32b15e95ab6b56828904f63e8a2e7c5cf04e15b0657e8b1306562bc2b5fcafd16260d0c52f4fb58c0a181c7da47b58b3e014c3da4da59b6a0a046d24af396362bfc1958af29bc75afc14282791bc55afe706827b1f095af671f827d1bb95aee21791649c975aec7d2827b1c955aee144827d1bc55adeb5b927cad730e64b5bc90b2ce1501e0519406ad6b125425390caad6712b425284931e895ac62568dc2ad5f12bc24b8e3aad5b377c13e8e44ad5709ec73656a9850a09ec7c356a79b4a09f46da56a584f63e2ab51ca6116360d0c57f56a19e163c6c24e8f10a39303f424f91c8ad3f5194962d2c52a755a5e2cf90e49bc35a74b4b828704f23782b4bd6971c155a76142828904f63e0ab4dc59f0b4a16ac84356998b9e4642b4bc27d1bad5a562dd827d27fd5a4eb4984b5093e4112b49d02709424072b48d6911b86372424e8dd2ad235a4425a849f1c755a4670e84a11c2537ae33486a09bab37ac13e8dd4ad1f199c350568d8bc21b9ab45c05100f55a26703827b1efd5a1e5d6833f150d5a16144827b1ecd5a0e2cc85a320f51ed601a87b5049d115e22b9192ad0312442548e3aacff59fc83e908b092641d2b3fd67f092212a4868567fa1ba12748614f9580a601447ca56598d0a5962b3ec03f1b8559ee2d5958ca5db181c04c92ed016959e65e48a8709ca2f4254cc125153159de0de81bb1741051e1988146aceb08b41a196408dcf1e54373839c8f0f1e1cb18d357090d58beb17963117ce13845f756738f061734af2962cac9b3d1424e8f22a70b16ac9c24953ac9a0d0c4a956718f2e193ab37c90b24f959b638f81bd0a5e1402b28c7832ca159ae4249506acd300740eb5667842e08740549100accb183422684128fd31fa4a92566387121aec19282c10ee62154430906baa4a419e100836296ab3b2c21490b0926b2d548338935086210b483546e7a8861b9ab30d18326b1533e02d82668ca714d4329484d89c6533a3f4c7e910994a4e2a19292acbf1a443c6822f066e2474b2ed4432169596e27981aeabab5754ab64a0b845a089450556598236122ab2bc5410eb95956b0d84daab57016cad55653844e0b04afb565188a25562b27c4090101579e3c995e6ac9b254c1958950ac9700ec72e5649883e10b475a55758f0e1e0c18d82232aea1e1cb23c1132b6159167aa82e92019590e82a8e8d085e408ab20c797073958fe2c3858d0c8558f6088813eac771ab43ae563988463c9a995c555265558de33d82dcac6b0bac7835633819e01c23e3c0350f8d58c627284e317c158be5458a8d09be2a4ab16c5cd07d158ae11e856482cb033c0b28070ac4b15dcb1254cf829e533ab14c7950f2e2fe2b13cbb31772137c5d856258af2190ab11c5a32a9d58863068416ac3f004400980dcac3b045c1b382d8ac3701a41f6561985824c9aaaed5492ab954663bc878309e655642b285cd2a3158161a184e52c09585e0de820cac2b22e443655e7829e1ae4809c4e5067a579a4d6c2e92025254e4a983311359584e1fa9611914221b2b07c5c50bed583600f83ecab7708ec31986350ef21e0c27995590aca5466add9518ac1708a41ce560984522474a2195eeac0f160c2c48642a23b08b43ca84e5123a14c4a1e88670ece23f488e5587844a561c1ce5605824a08b429a891d2b0f21a443687f31002561a0a3c14d0d76051ab01c317062a05948c851bb80a60f648dd55ffabfe0c6aa1ec34326a61a44a1e52ab8a6a4aaab00c4f1265d57fe10b836eabfb09041218314ab0f561c0c155fba71a1c844938746abf31554931871f11cb231c47255f78a6a4c869b881bb264157d6826855920a557ce4368801246157c62e285f2aa0b18f4a8255ef8f1a1a3c37255ed9e92124479355eb8f2e0cd4a6755e9aab255249645173a09645cc80f54cf845a533aaf3c1270d2a))) (q (ReplayFast.packedGroup 6 0x3c14b805d0c5e0f6a52ec03f281e093217ec6910e421e3416083251096249c3a385230d76246437188472a0e55b426e811d05fe07e448e82f70daa213c17e957b2a4a09f40a4950106a6297411d81ae83f30c9416081f89097212c42c906aacd70b049b881292cd62172bc8c527126d4ac629492f7256224dabc7c6c509a522ce46388b2af1b197c38a578b9b4e0bac6dc57898a820502bb7c1d32edd5e1e0528416af0b057cbc1c23103595e0689783daaeff1d1c966943e881b5da42ca840d0a3d58261959608959f155422d8ace926324c4437839eaefb17249e6577b811e30f2bbcd4430dc54c6e29a931b0ca55dde2d883ccaeeb451c2fc4f3397d23ccc5e45773869e0af2bb8cd7d095a32e2bb7c1cf00595d86baf9760aedb5db425484a5092634bc2828d28aedb34ac24e84af1ad614146bc576b808a58f295cc1d525715da639787330b295d9e2ab8553182d531600994c4aecb171c3648594aec712bc6bc4c4d989a12b46175761996a12b46bc575f894a12cc65854a5807a5294ba0461b8c0a0ff488b861aae730ff4b9c9748aebb1e7cbadc6c50e195d6664a8d74aeaf011c9a953eb850e4faabaad1190d324962ba8d751078d5d4e17994dcaea351f427357418aae154cba0574f8cd20bac16757498aa65d22ba6d207078d5d2e2a985550cce11da556c5530aaa199c24c974b155a11daba5c5530e82126429c57478aa6155424e86672e8e245aba4c7410a715d1e9038476ae8b10741e65743917e22121fec5570aa618141fe53cf8aae15549e7574181360ffab9fc1df0a755cf62a9855501fa11e2b9dc3ff2e7344c44675737822200b2b9ad12f19955cce02983dc814344ac0508299037e1eaab98c67105a147ce284848b090e1b249964085810a47cab97c60508055cb640884ccae572224b94c81b09995c9e27a955c9077032c41d57258d461a94a82572387261b1c3c450e9845601e4874571980de5c62b90c6c50e1d5c7e8768276ae3b0bcc1758ef8ae3729ac03c8a22ae3317541f657178af217e2ae9d2e305b5312625c8c48a75b574cae88b5b0d222f9a4fdc5a9275927d6550807914a527ce4f989f513f61a544d349f3aba227cc34889a0aba31a3cae857158d0219f43c44c0998162d9c3488c08ae27172c13a4a05844a089c5025711950e28dc03c8b06ae1f19dc33a8788ae1b16bc9df570b8f5208fc27c8564acbb08bc3ca965d07395c2619f97078f2e5a32915c0cb2455343e6878222ae0b08ec3ce916909e6453c2b285412cb11ee609284e103061ee425d57038ffa219c1cc57018d861b042ca563b845e58eab7fd03f209a127480f56fd82ba08ec3639211069a06bca449378adf71ae427186e8adeb0d34952568d845e01e4b1dd37301d512f60a784e30979103e2078458a2e31e643ae48358bc21e4c0619175106a45c2b06c6c5047e0d3c0af932d259206bc022935289ff18bc1c6855310d221b443288b527f2237c27f84baabcb169497655d78d4653e2abbc2c304fa35eaab9cfd305d64132aaec6c509b155662418520837310bc0dc54278aee15ecaf295bf091600741f651b78d2a1a3c5b2514b87d258b4833c5d10f11333ea9385f292df15e42c4896e978b477c0fb4af78c5218ac59949878f4213dc2b24977827604e41ca92390446071c965496f8e5258ea069c46501a5250e12082ac81a75bd415780d29273005c00f808a81a724e42b0845b2dea152c231837501a610d41c084f70bf613cc14d82350d5625dc0fb951f039607144a18b6316ca2b944b791b7130e1a3c5ad4987999e3b524a1c4f309ee13744a182d92a1a565c3c182a70af64a941e9831d12fe17ecb56914b2dca419c3c987970f1e2f124a1c6ab0bf61374a88894303521edc144897e93074b5418d49438bf61aaca8881ab008e022c031831315ee250c58995d71fb60ba478d49438bf65b744a1896f22962f9c3c7906692ef0ed41ca8139031e04ec884857f2472491a069c9390ac213cc27b96f50a96118c11a838112ee07dc0c780d292ef1aac1ba84dd042e072c0e381c5090e034c21e8e952a1a25dc5b18b6516b655dc5af49778d5617eca88897712ff5a3458a4977928625bc355914b17ce1e3c833957292df17848a5494397fa17845fd40d389ba06840cf839501a60aa492340d38bf60e5406982a5248d034e1ca94270446034c06b843d1bc20ee4965898712de250c4c189772cbe25faa13c219055924e6b7a83950a96118c11a85650a9a1ddc3bc87a108b6557409c813b1272578caac960d247244840e392cb00de0ab249cc23508c6152cb7a854d0aca1ddc3bc87a108b6557409d96fb03d20dd449c81b321ee087415695830b0647f4a1390f70d562e34b7290fd208e414c249904092730e540c683530446034c15280d712720c6a8a5cbf917ca2fb426f914aadf708d4231854b2dea15342b287770ef21e8422d955d02760e540f49264aabb07dca8f8219039607148ef81af063a0d4c35582ad00c609ac045955d008e121cb728b8324664874b6884b11ea55be603483eaadeb1194b7a56f7845e0e7a66bcb9319ae46d2b7ac4632de70dec15e483b8c5e4b9441d82a2ade3149c23590caaddf4dcc07456ed82ba06aab75ce250559452e5db8bed14822d84b2f8bfa825b00fc127914b025941ce840849b20e54a66117929901c9) (q (ReplayFast.packedGroup 6 0x1074a3491290026041420b9003087e37da797c0731fee0f34bbb8f2f22513fb620e91fb1ff213047f6900d1a1e4eec7fd500da77640327fccff91a1e401a7f6d1fb096e3fb46879284a00b3fbc20e8429086212b424a9005255e343cbbb8ffc9fdb49d47f652af883a5ddc80852859fe649d6b958ccaa00b1074bbb90049a6334c440c4fef883a15ec1e64df79fde37d6b9593e29b0b44bc9f14d7f8b3200e426682891032020c3f587cb01620204003812e9af71074214843119f135de20e930e9ad319e4687c505091533e61e6930f225215e46fd8df500260414a988df6995f32bc673901524a23f9a673c5ad0b5e3faa657cf050b5a3c22456c289007e1b64456856f27fd312e0628229070e155cb20947b10da585c6254c818d8e5bd2374c4df0dd1312e435890510da22843ef8797045e4d7431480c50b32111c07486050156188488b972e984749d407347c3829a1f0cabd461d844e02c496d45bf8d221d32162d66122d108862bc85890d5d01ee14495a4801332042df8d7f19ce0264004803b058a20643e980b9086235dc05980df10261ec440a917b0b4a01ec161821f0722088410a821b07260e541c782bd0c8a197c30e8d7b0e7616ec2f283830daa07d41a98d0f035e29ca2dfcce70132002401d82c510321f4c05980df072a0e3c9d19576858b35fc161821f0442085410d8393071e0b145c98d8504f255dca1c8d0e801335fc64085a50f0200241c7839103b20e0c3bd875d00f635dc39d821f0442085410d83930862077c9428621195e23ec998881b19f22e4c171945d1a1d00261c7839103b20e0c39d875b1afe36142d08c81001201ec30e88fb10360b16162925880f7181c6734009871e0e440ec83830eb636146bf85a1058a320467386070e764a1405885bf195e00ec128881122563a6c0dd82c323720a7400482570876148c611821f070a08549878c4b035a0144541807b0f2e4aba2dfc00904ae0d7e21d9252858b0e441c994a0801300246bf425f81ee122a12ec4af290909660ec80b880130e441c980091b0a09649cb8cf884b3339c30385a3075a0b0c640842f007a026412c81d9236a1f3c3e9912b10324d14a9a825d04a109666738c81013200f421786070b460eb4161825922564d14a9a825d282e496212ec2c7058a203412f87aa84b30e441c788f310ba040e39d83828013339c02194db093a35a49dc8cf905d619a42d183ad0586308c1c2860704a2204440c8815225620f440687d322f616fc12e94f72e9e002c081835f052e0964640842f236a0024310425d85860974a9a8c80a9b7536c2178c80aa0f162424554db87220e4ca4794a185e60bac657933119f148fe33380fd247d51d6152919083fb44ec0a18145031e491a076c0452e6d039e07381fd01d9507610a821f03594d2e3c881bd0a5e513a991c0c52646540a93fd27f03764d2a9f6c5770b061aba986d19707e94b7e06d92bfae2a563a861d2c301d542663638714a127141c2425075ad265a82835d06b16c60d14573506b86720cf458d4c099812574495f4d39830a34d6116930c9a5b0ed407f4d27820e5cc2684c7832d9e0c6267bd5b3044533ceb8e8feb05d23ca266fc5ab0b3e408a651c49109523b0a000d4a1000131c680f903f093e3c4a339c67320b9263e2c3857f0be925c62c085790be5170699780c716fd0b261ca87a50c6e1e22148c3370d220bd2132c39302c256c412dc6c7062d03fe2ac893480af51d4132400980760924408912b2a6a0a7430385a5102a45ec41e9107103656348c082270f1e03fc133800900ae41ac40540ff8ade170416888e301fe083212bc25719e6337c6388d35268a44ac408925917260ba417582e3194634e4a2e8d0884af33cc1c8838f18e200ec12b82e905d60b8c6518d391a12517466f8d350b4a2e4c40c88150fa645ec14883830e761d6c12d885c852334d466f803b03b207d48da825b886234b212bc2910586337c6388d3527da49648dc881104ae096c12a89710f55095e6388d3524b2204466f91b927da0b0c1c9898f0f56095c56f4291872a0e4c1618cf3001a0b241658b2719be31c469a82910b4a4964408880d04b22b7a679c39107260e3c679941d276e027c99882db1a4e00ec651866323aa1284179816d19ee27ea835c66d235931262259552983f1694a158b9294bb16ec2f349c58dfe49b248ed13b008a54bc0a181eb22b1246648c8f5120fa127c8614919abda12ac24a907490bb181c31042818b760be414085e911d2441c41e8267000e0b4242ad2eb2369214604c87aa909710d49da4847a62a2442417c4b919950de60a283790d5d1f9e2d494db2d1d1d163c88337123a21a4ae188668ce7426424e90928b6f009c826903f093a128480f83d11e2511f607e83618942199c23e42ff9fba31247f042fd81320bf42b48567105e0a5a17ec24d038220442b6912b052d07e62cf8289099a4b7ca3c41c1983e093202ec32505821aec390878d0d220bfc42581f9108e2464493891d2a0e55b437187470e8a00fc26e84a70b32148c17e885d26e245ac1b183610406080410281bf0382181ca92966310a2215432385b714ba0a2413e906b025e1f943f388bd09d2271440687ab0ce612e402e506b89ba138c4e2906b110a20fc88f9793101d2716a8089c4a0d741ac457880b2f2711e4339506b9066) (ReplayFast.packedGroup 6 0x2bc6f984291fbe02341b08f6d1f5a10740848257001e51a4225914b2ce6105497387890a821b14353400f885e04147f083b30506014401880990b3233c467a8fdd05fe332cae2829d111244bc07188330f821f3400788e9268a389c6b081bf0f8651e2057c08d020a10bc1b08f6d0b7616642188fe508523f7c20e80f3015e105420b84670ab214142c085790b1219142a08fe31fc255247ee805b097235ec1f08feb225e1a9c47486d50bc502be217810501e610a47ef84311fca02341b08f6d1f5a02642dd841d087e112c7ee805b04be1f444758429085e04147ef84311fca143410b8fe106c23db47ee805b075e02347d68607013216ec2cc883f101e15647f184d509722fac51e8475015e1eba12fc3af0a0a54c42c4920b1df200e464e888904be003a64ec3e3096e12123e8c105085e0d847b684291fbe112c7ee805b089e10fc079808d1f5a026404783af04ae456477c80392b7a1ebc41f88ea8d534f8c89b94b886c3041421784291fbe10742188fe50212095c1b0855b24010d860468105085e10a47ef80d11fba16e41d782530b32095c2188fe506c220c489588110fa237cc03192a101e6023c14d82a501163eb40228b9324b248341438cf30cc63f443ad81a3240648440ae86a90af2326ea7f82228fa3221c2dc83af0b3210c421781051fca10a47ef841d0062014c9f18ccb087e20ec20a8fad0a0a02649068fe108e61eea1b0c253085e04141b092a11be602cc082842f08523f7c0688fdd1bea0232059c429085e041441d80b286c3041421787d0816754d47d6408d885e04142188fe508523f7c20e8fe7011a3be40598f6d0b96197c2fb857919ce236c408912b114a326c20c953109f656f41b08fe0993710bc082801b23221f467d6829b2a690426307850b0831034622597188167041421784291fbe1074059844f021203bc23340b3820a10bc7d6842f020a10c47f2808d1df200e40688fdd016610fc04c84291fbe1f4402d85c3075e36b43d747d1889a56f428295bd01ee095c2ad87c9ae2a122a059c105085e03447ee805b0b860ebc0468ef9007233c42188fe5085210747d680990c0e15647f1810908ce037c0798df302ea01f43e287c9225644bc05087ab0fa254d41ef80f901660a7414f81dd0fc50426082842f0cbe3f9a068c105085e3f9c12b84311fca10a47ef841d089647b400d806d082a14342ae8222811b10bc0828fe708523f7c20e808d1eda042441780d11fba112c8f6801b082920be052844f08290346082842f08623f942148fdf083a3db408480d1014e53fc20a85810af2117c2fb40d1886210bc0828fe50aba095c2ac8fe308523f7c2ad841d021259940688fe10972088c64d8431085e04149258fe48be709ec5c94109820a10bc2188fe50ab23f8c2ae855b04ae10a47ef85050a1614342a085431fc20424225844f1fba088c25c8c9b01210426217810504ae3f847f1811d08523f7c20e836f0be63f7402d84b9105e087426a81091be600c443f8be1173e2b145f88889016257dc3e6822500f920be7f18fe104ae17cc7ee84b92a4e44ec111882f193604fca62962f00225884b918cf69937095c0b69159031a37cc7e8803104fe21fca6b8d60905f134c89086c5298a5c5c20b45f3aa4e452c8f6961b02ce088a080c5830af617ca068d71528ad0236217810504ae10c47f284291fbe10740468fe10a0a515cb32855b2e290236214842f020a3f7c2188fe504ae3f9c0468101105e0342487c50b03f520be2e5910d085e04142188fe519ce124c2ac8fe288f7197c2fd4101885e04147f385cb048204742148fdf0772095c20e86630cce32bc7f585950c1a183cbba40d188d2172c8868105085e37cc0188ce70202197c2fd958b0daa3f4417789fa811b172c04680d10af253fa068c063008a4a84a37808b01a24562046c04500c650b4910808d246a17e2084c41d01e6197c2334101885e04147f086670b423f8c67884311fca10a47ef841d0af255447ee84b900a611ec080890f04f60a147b68fd1227e197c26a85fb17da1b54a6a4105883a494c20e810502124eec78245bd8b964432084c4290862107467c8431020a37dc2de8f0302123bfcb95882f0ab23c022dec41d24a504266fb80530062041464e8c9b075e11a477780990c0e01ecb96972b0f56038c07080a11996054c084880688f744bc45283dd08ee10fc27d8412820312e4029803b08522e4c4088819225e229404b87cb07c20f7423d8d6100fe16f4080817b01c21f8a6bdc4b90b720ebc36c84930cce35ec00383e1110a44bc41f88e711d2203c989869a9bef0414214841d1bee35fc9298efa9bef494c77e4d7fa8d2112c1ea80110026500c1f64d7b8cce16e42d084b90db211ec45388a50f62243ca3548ad88960fb2082c41d020a0054894457585e6474a082cfef1af601cc20e811d085210c46fb88ad09ba4eec7f683cd2eee44a42ba81051fed22b66fb88ad1afd3cbe2d886ae9aff35ec039841d023a4eec1e69777225215d47ff900302ea35fa456c8ad1bee3fbc6bd841d085210c47fc8d0f02ea4eec6bf8ffa915b37dc7f78d7b083a047421484311e5e401c95782f311b6205c47388ad20193cbe039841d09ba40347f685d9079a5ddc8948575200137de7f78d7b085210c48028fed1af6107408e842927763cbc1e681058af2))))) (q (q (q (ReplayFast.packedGroup 6 0x4fe984896d0b1616142be858f12b23f8c01583b500320eec4f8813f024a43ac791848f1e3d53664f284df13ad27e64fc84e513e13ace75984a909224112a6bc217035d51f6277947d078552ce3c8963aa6c31e5c328530992ae13844eb500993ae1374984936109ba40244ab53dd8c3259fa937c0c524dd4e1e9ee96f6a6c313944f25349845206f40f0528584520e62904c71f0f221d1a858c09b0c160a62857c227264141963639378a0130edc1dd93129fe34d249b84fe393ae00ac1da801907763f8ca5994189fc7163c2be94d69d3336b474c4fc98b56567a7b8c6c706293ac607992089c7b15542a9847e9c3f00ec04d92dc9bf31694302936104a117e62d593868b270de4079928506f113f685784fd20ca10a474c44fd884213f22b4c0350b4a50ac12644fd885e3ac2204c6050842187a1fdd3e92a690de61da83fb1c2a0de44be83b50512164c83d4379876a26642c7802b13620b747f182eb05d20b0483f83791e410fee1fd8043133213f42fc840905c60bac4be828904f6164c4be83b520923e7c1d09237138e3b1cac98fc9053615a41db83bb26b2276403c8957069a59744f245f980860fec27e897d05120a1413d859320920c0c7cf45938afa16142fb85f928660acc4a5923700f232044ab44098afa16146fc8409051209ec8048f710bee0acc91b4409876e3fc40158019081113f62c7802b00320edc16e84fd1fe237e42c98409881253646b044098b5610222c9c27b0b263dc26fcc3bb1ffe3c0424f89d689fb163c01582dd136226642be83b907760ba416094171bf229c479c8f4309fa535c7a64df993622664160941705d600ac00c83b9077637e485890c509fa52cc86b4df993622664160837986f226fa238c7a125790de62c7802b0afa00641bc43fb9332163c015857d07720eec7198e2b07f626c416e8df905d60b04721941709fa535c71e43fba9b6381c2d580431332163c015857d00320fec6fc82eb05d2390c6208dca87f70edc1dd935913b20ee47158e331c3e163c01583ab06060b7c6ee835d00b6505c238846b078e21cc89787ab07f6526aa6dc3bb1c6626642c7802b076e0b8c6fc82dd05be4d641ae89d9282e11ac4eb54d78eb61abaa6ac5a32acd463e175918ea99f45dc1e351a5a34a0202a50c77d0eea1c42a42c22d067e5902a38c5c3299d51ae1da83bb246641fca2ecf53093e4312a0cc4dd2da1269e0af9418934308944d389f32636268298ac541262948663c980c50c52178490c5439861609d2a0cc3b7077613cc26a541787720eec4df92b913b54ffe14496aaa6cb0ba4808534f845655aa994c2af138d4c561dc83bb28d94c4e0af84d4a4d302c493453098d8a578a97cc1290d324aaa8f6c54323d94b6e11d8986a55f1b1427895e2a50b008400c808aa4eb431c24f8f54a46b42fc83c849d21ad483637f9304a3db072c99450fb81b643ea8b5d34922d544de0649183022e0502806c6c7062a48f4b0150078d021212802c34d2611400e118934e9ff308c4aee4ff7802a004c0f681d69fdf1e2428887c89fdb09547c14fe795f2017458a4fe59b2e10bc6444fe18ba21b149e64d7f886a35fa77dc5ab1df53f7e33c86ae94e33d4c1758f0094af2acc52b812914e13f763cc87149f5b19e42454f038f061de438a4efd8d461a942ca4efb80864be205dc0bb21b125de1188977035d0d5e36286d106ad3ace80e8493204d37de79484a51e4537166e28f5109523d7a6e2c4ab096a43726d6cca31d7612747654d69926600f498a4d0f8d8e0c6a67cc6c509ad33de79284ad211133c636c8f9299cf01041e24caf807a32762ce85bb1b8904ce24a81328d1716ac3454569807a026405a87cf0faa44ac43e82970ad20f1264dd471225124060af86c509ea135a477c5cb0f8123868bb953a913f009c2fa90488fa31ae4271814f0c520314223889f09751f0e3a189010c951f060ae9582850319a417382808f5f1b44ae444759d6654e2239c5052cb1097ea0c934482f708e4b76410585824cd49b2932681674d5c28296311a1e13142c48c9a815f014c1d9912f0f5611cc665408d8a1a075a007c42f020a10c47f2855d020a10bc2148fdf015e0294053801b04ae10c47f2841d0446003c7ee844b08a20d841f684d10b02104c285855b0f11003e082842f01663db423a8df308523f7c05780a7014a095c111814904be3f8c7d68023011a33c42188fe507ae05ec36c8feb1ad23f8425c800e82f70ebc14180510062181c2cc91f728f205ec474912b225e0284a9a93e3053a0a7c3f140b3820a10bc04684751be610a47ef825301a23f74b95972d27c644ac0594475820a10bc2148fdf015e029c12b801301e649921b0c44b2a41097e2178105086215647f240af885e04142188fe50ab20234082842f06c23db40578df3050601440188fad0b7616646788cf51fc6097c23a85e70bd2192432386df0dae138c04087c52256441c9a28e27264e213c470897b0e46503223ac25f020a10bc0578df3011a3f8c1b08f6d050601440188fad0c0e33c447488ef2256441c3e595351c4e020414e817d02f6214c4bd80a084bf041421780af1be602347f183611eda0a0c2dd859904be3fac36c85e92e5223c212fc42f020a095c2188fe508523f7c20e855d04be141441782ffa6ae35a212fc431085e04147f2855b1fc6) (ReplayFast.packedGroup 6 0x3e1413e905488e3221c232898b110e118c23882af104625224a1c22d067e04fa411c0d31046273c4ee89c312f22554062970888e3262c15788871316118c41189870f42262c411888708c625344c3857f0b0e17dc121824108e215244a1877d0f060ab410c899b86de0e0a4a1c5910afe1abc38644718aca11c4109899b12860d44781494d904615642b1894d130f25e42bf85870bee005c00f808b0482378418e89869363031416749a7845e59024c3c9cf129227744e196e313c5259e3d784f8929b208c4c38967139e25244ee89c312aa25e48fc894c92cf137412182410d8e0c6c0a48966934314a4b56496792ce27744e189552bd6265a4cdc24304820844109898293330d042f0813e910f262c15988869323022c4c4c24113034ffcb53497d9cd209ec6d4494d818a5c1a49bc21d055922ce11796e6910f0ac4411846690870cfcb46482381b619044a14821916624da325c6bf1299182630486130c951d362c8857f130e1ab23a5c22b00f205fa37dc65f0be918ee2bf85910d5d0fde31d82ac859f1e54b1d41bf8e9a1d7c3a541718cd2170c2d38037075a014417382f928e2208c4109111110e1f2c43d8843101e526c6b0807f078a53dc167862d07ee03140bc8171037e1f8a377c6ef0df61e224b4c4b1093e41024abc5bb0b3e09f42f449418f061de438647f18d86175a2c9cbe3173a2f840828b868b1f48cc5c1941928b915f610c81f6891f2d3c5d98b7d176a04145cb446f808e022a236c79128e60e6a1fcc21d08a65c9a1dfd0c91d7a10a485143bb85d627ea1dcc03722c90ede254849320e10ed625284a3091e41da1d5c34f0705070e55e8398827f1e5c935401980322662015c4f70b1d008627b854c803304fc2c98019004213dc7584019827e164c01084f70ab24abc0e191ed003200ac0a1857d00420ed41dd89d912ae275c4ed812708d63c4478f8f450e0612bc7a541c38ab20eac01084f712d200640158143255e15f409f83bb13b2255c4eb814f1282048ca84818313b6505c3f8931503861ff432989e887570064010802b09ee050c2ac92af07560ed41db83bb08c211944ec895713ae25a44e889cd024e14cc1dc8dcd1e463d1479883f907ee00dc1df846f08da46ea1dcc57d00420ed41dc83bb1e6e3c74787849d0e063d024bac0f31bc125ce8c4896d8fba21ac1cc46738d7e25b22c7c54908e11616315930d2ce115f62be802112ae25f42c79329246e32042c2458f866626622c2c9b1064226622bec57d063a163c01582df12e619cc01086c70b0a4ca4b014973930225cc191897493030ce4196899092a7197c6f048cb91964b0c492485790ae204a0e1c1c30376276c8f6896892970e1c0de94548afb15f4339c33f066a25ca2c5c6c7063115f61b889c686f31a5419b965c811300dc8d240218042162c1bb89be804327a401089d70a4e252a010c0210e3e252a010c981027e163c2be86a713ae2794347898912a634b433984410f1a155c1db83bb0e8e249c46f86b90d7600849ac89b0804326dc09f8021003213e44f6837908ca02224c0c94b0e3e04fc2c7857d0d4e275c4f2868f1312254c696867308821e342ab8747124e260446f49899b0615646c84981934e275c2c7857d0d4e26dc4f2813f00560ed400c83bb0d7227b40698145130251aa339c13f076a0edc1dd91e10ce526062ac921c92bb1c7438d880e92b3014c03e4953827e0ee485b494f8d760cac372494b8b16505a49fd0f91d151c968408e9d084e41a22c5c7250b1e15f4353858b13e60ed41dc892daa9a3ae483684291d41162e4f2894b0b1e15f439286a7027e0edc1dd858b23da24b44f589ef0d1e24fc9ac89ed2de211ac2ac90c4927f253c496c9d70b1611941db83bb125a4d6406991ed13ca252c49f837b138d24fe390839712a62564117822d127d2566347878d027e0e74bbf88690a4e246c4ae95ee8b17162c4b4494f93ca252c4d9805d133525364b688b32f2124b6069846512b1162e39289e90b1614d44eb458b8b16275a472c5590879162e4f2868f0e4a23943c687210e8e24bc400892d123606ec09f894f268225342c586e4929f26844a748e58b1e15f439286a70e4227943c6868f0e8e249c42c9371125a246c0ec835d13120e0c1cb932913020ed41dd9075057e48dc53a8f8b11ca0be419d897493030e5c994813f28d60ed41dd831d03521b9485a9691246e1aecb5289809313076401580190289252e4f48725a62a1c92472c989132209544b9472593ae276c4db8d2d13ca0e243928fe31dde273423181c30a52252c3928553071227844ec87930c521ae447289369fc711944e64eef936e2734777895901a625a24acc13f0042006427c89589ddf0e244ed8725136e34b44e684630386252e2a989e5076e0eec9ac89a712ae27844a589b10f2618a4062934e9a5b27444db845b13992616116964092db11ac56b495d876e0eec35c86bb12d92566044837892830894115894092a33bbc1758ef4929b25744c2833d1299162e2c7857d0b1616141db83bb0d721aec4ac935912a125764fc895d0676253a4fcc339068a2d8a4fbc0ff09f926de09f83b91a5a164a4c0c3b7077626049ac897492db27dc9ac89b6827f402426e8fe3027e11c44b649f18f4215924b6d4d913b104fe7f184dd0b1e15f42c585852612256409f937513f1)) (q (ReplayFast.packedGroup 6 0x1864b5c4c3f844e14dc9344aef90ba445c9e549f78bd2309c04049d18c8a27424e6c57f035927262d686ae938301b4a8b49bf8162462a4dec0e90ec64ba43eb4233846607da06cc0d90059061e103818693771c844df49b98b5a19e438086ac936f134c99786c905b926d6109805f233126be2c385cb0b9201c401649ab86d60e0a195c5a52d150c063ca80b706561aec18049a9858a5c645bf49a58f061de438749a3824e0cd4270814f2b6e0e624cfc04915d517b6ab294708bd7172c2fb45678bda159c2f549778066511a410c5cd20cd19ce4108672803300644bb499d80323bf2076c01901d9103600c840c932f0064bb4499580325d924c9c0192edd264600c92f48bdf00642f7498d80325c024c4c0192e4925d600c966692d70064a82496580324dda4b1c0192595257e00c8e9e928f006498848b180322bba37dc01923651a0600c88b08b2b00648ca45918032440a2bfc019220100b600c802c87ab00642ca42fbab2a4b340df412b8d02141c24640878ae2024a014c03f2765007e04386fb063a0e8400f82f707aa0d4c37886fd025618ec16184710b22090c014857f0482005c39d83770ea21d6c62087891dce3bac76d8e511db2188c2188607131200ec9438c21058246744de412b82560bec31d8377132604a44e042fb8c760ddc1c089628257090437e86f1063a0b0c238824305f6251c31d873b07021d444af896b0f120b0409586231cce3dd40078f61233a57924a3c94712c90bee1ae82c303b20e0c3a887890c460bec4ca812913910bee2388229073221a4432884f23360a8c10382fb0582265a1eac01f05ee1bec1d083d506a524e6af9839a87f300fc1dd43d5803e0bdc37d83a1063a021c2bf8241002e0fe41ea811d1272424c4ca899f12be08a41cc8869109e4da44d184f522123b947d043d587f21bec1d0831d010e0f540148241002e05144ca895f1dd63bb47288ed9045249641cc8811102a21b4895917b10024d14a17923087ab00a400b814507a90fe600f86fb010e0e041fc893912e90fe617b909304620e8418e82c308e216440148995134a1e441cd886910ca213c8cd93692456268c4ce89010916072c1fc912092eb1bec00f82f72126021c1ea894583ea4b6a00fc01f0df625141a689ae877719a41dd4945803e1bec8498997128a1bf438185910afe1abc68782110eb615924a3c5910afe30fa4a2c0870052005c49c814307a924e6121824105e60ba47bb43d584860904acc40258052005c0a1401f8df60e841a98945003e1bec1d0847105364e8a00fc01f0482005c1ea89b7004a24e485a445d85d23b621eac01f002e2642012c45d0076169437d83a108e20a6c15e86450afe005c49c8025083a460447c887b2212021c12083c5128d0096043857f004a16341208017082e0f544e58961885210bc7c4445d8df60e84238829b057a021c2bf8241002e117449c83d5139610bc4a3cf8f051237624a2c2410486021c4a2815d06361ddc079823701de41b4014801712c258acaef81ac928b449c37dc241128a1bec4a34945848609047b889af010e090c2bf8241002e26344a28f6b1ec639a47c2803b12ea26263e787d3225620644c449759842107421783d51ef125164c68321128a09044e68974931b037c4a3c01f002e022c4a34989a68a0b0492c4947848242dc6f040878482021c1d0894708e20a6c15e89390afe00942c6801708c6197c22f83d5082e392c4c489cb085e10a413e9068928f251c4b0c57f08c2005c88480250b1a11942ac8417126a272a4a3c961128e0904121815d06361ddc11e8393002e159407980ef035a07d4a974961939a08f415d8947010e0e84238829b0b2215fc1ad86c70f421184b1f84652e46258426e85650e1a1d4c3574961804a163420b80170afe0f544fb89ca92ab05041c1494788e209544d7408788e20954043898d12aa251c875833313560dec15c837106fa25844dc89a91376089c3c781bb0e424be44da50eb810e11c412a8955048242dcb4e90eb08e209544b0898d0052005c0a289b50252444613e8f16a1d711c44a380c306f60e044d594b3137542de32f898f8afe42da4aac08708e2095415b89ab131a0ccc1208975056e26ac15d89b90f2e0e6c435890508e218ac4aa4087848609047b880870df70aec4c78974810f090c1208a75002e007c0438de10afe3dc437d50b78b0e17da85ac2411bab5a146ea509387420d42838c03d078541b61618222a0133d8c13e8fba9fc739a413e8e8c9e63086c3c44d0f848609046874eef845e0e721dbc4a5076d3ae631593609d63108ca524e778b3e4faa6c8c5ad282921363ca884c93db08ec4f64d838d02424a696c72b2bb109762d3825c82f70d240bd408582b602125c1c4f72df927ee0e7955893e71b04aeb49ef80320a6c2389238909b0d0c4264653844a194a4f6d6512a3127ae3c8943c93d30cf488e49e58b4a44924f1c6791b7d214e1c588528f6b0a243da49e1895a5ad24eec22925ed02de3ca80b693b7391c0ba8f5693b3164401491fb0b1e274a4ebcfe9001e39da4e8c29b05791ece8bd87b2939f21b41cc49cd8afe161ca1949c788ca118c15e49c3807a46d24dfc1bb25f126de0458e4a93675b6ca8d46fb8b0e1bea4c5c5e10ca1261e0af972692ab1764328494d8f225bda4a4c0c52c75221e94093029047) (q (ReplayFast.packedGroup 6 0x2ade55c8acd00ba2ada6d7ce2f1b5e10846db4e2f885e108c71746e98d721ba290ed21d2b6a48b478f49d98aee558a31dc63b13b1164e2c98b5aab6756cc3c44745845a1d12b92c36905b55c760538414ae2f43b48c8570986d2542ab83c0ef27d55c0eb879304ad7b0ccc1a08b629f3f5af4144827b1f3d507ea0f9180ae031e541cd49958efa2652b7ed3eb2b2e29d2b7bc2c304f20b0c13d8c38adeb46a46ff56f1a0920a2470356e79d2210c48294ddd850a09e46ee56e384a609c4900c2c324015726a9095c8adc31c7c23655c9818e4db41f44df9876237e28cfd19f2b9126de4db87ae9f330a2413d8f98934708b44d156db9ef20a0c6ff47e589361f92054c21701521642596cb2d051d4ffe4c993fead3b3824144904ea9971674a6585e2ad2709549154a85960e5a4c5984a6993f229a4199833b150929a65348b628d9b2c2cb4e8a8a8baf1b342eb56d19ef209f481156b584f23e9a534c345068229a2241c48302813d967b2827d1f855aae1c88222a10712c484156a79de63f3c2598fcaad4b4ebc38752438aee490ab50c0a71326106a178c03305e15a761a2833f17715a4e12a8b84ad2315fc016913b035d5a3e5838bad2d0e0c9c6408b84ad1b2b9457e831f15e15a16a829721229559c6b8c83e92a424db2b33c7af2e324cbaa05c27104de15dca0556638af20f32b30d567256d596e89f81acaca3559c18d44cb89961e22b26c61107a958fe10a821f035556962d68751199d1cc61b787312b4958e6abb8f58ac6b1e0c3bc8710932b18444ca561b8e620dbab04c77d2c11585e4c6870ca347064c8d1436b86d6143c7fb56098c22559aabec11328b91cde39b957c95675c548fd4a579566295c54e55f79d8e1b6c76553118f464c42af9c7a3247957be4e083eeabdb008c06e55ebae1e1ab42bb86d2abcb43b413755e3a4025c7aaefc9151269577635d9608ab2b1d4caca55dbab721212aecc77d06d20c5aaebc06704e957260f68934aab3556478c55c78f325c8a038c15b00e1570e9008274ab7b0c2c3c4416391ea058a841d08321c556de2588f1eab6b3c7c25a921cab674b9c36683d49fd33fa41748f26ab6312d476555a58e6a0f52aa8c5812aa102ee9ad80baab3f3a3c74284251d155666b8a8dbeab2b1d643c44f3f9d121b647464e63ac723cfa72cce571cc6108472c558fab1e12c42599026ab1f408425a9052aaff12bc78a557b896a12cc83c5577895612b42539084aadb20841f6556b9e2a414c2509040aacf1b3c36583d4aacb183c3c4555985d23f6283ecdc520f955462c486d2aa9b1bc437e8788a10712d42599082a6c718a49b144d18dee1c243c444c7898e1e22036c06d09a1551e0c7819b04450a0636d859b050154962eb8594aa331b1c38754398ba650e2a8bd05920a212cc78c55058efa1dd43874fdf821e5172440c6d909522204aa04a0f834606441114193832606941114277a40209da504c991044527fe2d88fde93fb283c50489ff025227f2504c125024e2822507ca07144e048c5074ecf9d9e3082a7fc79929ef16543ae51798afe45e2a79c1df29b22062a6dc9930a39536601c87eb0fa6551a9ead3d504914c062d4803f260152b62d285a91ebd5296ba184e6a91b1e143bd8710a2b718148ad5473814e02948ac546b85e63cdaa2ed2e305b9515628b943ca88f195cb07543d8c1e106a28ac5151e6150ce4cb851ea82f118c96d85fa8fcb03f40ef80390e7e1f9409a528181364a02a0ac34f0f461c42538ca7105e60ba4805440b8816146aa00c2e905da3f4a0e6c1d1039a00b2985c7110d820b72268c4d126154ffe0538418a583084c96053eb8726057411153b3894613a29d8c79d0a8215929ccc4cb0a0e14243c489c108a14e3e3ce85490ac94df629a9308a6ef08ec0af965a878316ac1e0516b93de0ab2173c2e722d5046e08d868521a54d862d594f2a69f29d4994cb7f09114c960118142a4f31364aae9278a62b1b1427a87109e3f4c549928f4b095e3c7a992c49709323ca298ad64d1eb14c4636395c6a61b0bccada4915882e1054307851c908b16a4174803f2762211448a881b29d94c263c695daa60708a4b8189dca5ef08c4a8f81aea5eb0114a5647f9a76e10d43fc52e9931a1c4296fc9c107d94b2e3d084f12eb514e64698538a20703cc88152af82da496a6bdc2551075303636c859b097235ec6065281a4b200ec9cc526b8b0615ec2fb52698b86203291cc8130f62509291bc03504f64df2919c667281948c694e82b3244947b62c186aca3c307d498e51bb8876326a8d9c42f270946962488efaa32b0044992518b808a051239fd131114a1cfa693c83d1a4d45ae17c8d26967b12e488b9401167944968928339066629fa892ca5f066a2bf288ed48d0835445e25c887e86b31c2c0d08358a20706740474deb8b520bac6f547bd8c0e1ef25cac341172944068b58398879f44a41e68011079d43ae2a59374a16f19041ca92dea16b1a6429a8746a0db0a1c14295ac95af1afc56b506785e658d24dbc0c7265d0bc61788173247d058e4db816309a9220643c887511ce1ec44404fa191ea4ae27c4d6e106353bf674882eb1ce93b9e1798ef69dcb1cacabf4e9f8f1e18649c749f78d8a1c424bcc4cd006a204440c8813220e1f2c3d88e2705ee27da00fc01f12f1343e20c84589883) (ReplayFast.packedGroup 6 0x5fb48a3583394322bf458488b3162160c69648b13161a137c585582f9616297c2728b12b05b4804b8b44cf899e36fac07d719301d60aeb2382dcb0530124a97431f95ea2c0c18f8ae8add71904b7590fab04f1aac3a895ebabd61e22036c06d08b1485e0af932f242e09d2c12c215043e06cac11c77d0d822f0ac10cb1315e20c9457251ef842647bac0fc5c92bdd6076b5e8bb906762d3ac0dc4a917cd6056c0a8da8b03309e46ec5817a94245c2c0ac2891d19604eb4f901e8a2b14541115811a76e3c2c2569026ad13549c1ea4ddd9bba5a22912c5af2449603e5bf83e92a42174418c58078c82601ac00c6c507dd0cc61988a5e995f45cc7038f7f20923a2480f8283195d5bc6b7882873001601e06d82ac86632bc41988b12a81f16eca074da5b00e3694145827f1cd9603600d81d721d9602eab38314ac07580c8994ddf850a09e46ef407d806e01f2c04c59d0b4641529dbc4a909563c6a2fac5ad0be94ca699493b6b00f3a346d482831cd1601603c822b2431600eac184d89e7f3cfc7485801850a38fabffc4132b5d5ff682c82f305d63c643588fd8aff73b7413d8dc0aff35aa470746fb8df21bb437d57f783d243b2bf6c6770e9e2722bf5d7f31c490cb619697eb2fd95fce8a78b0509a613542e995828df71becb8789c88b8316b42f541678b8209bc063827102ce485a78ecf1d13f25fcc53557f5867a2c4abf9c9f906762a4a78ecf1d16255fc670487411c195fbe2d79404afdb297c1918af0afd70ce41908a76865b2d04535832d15c95fa6b2382de94f727e419d8a7a9fff03ec07e8ffe92a3254417482f31f615f6e36397daafb31bf4b8797d8aa474deca914b17962e37dabedc95f2fb55f9e5dc85e1176d547ea8f831aafab5f541f7458596be2d5c5a78b2916c216145ac4f7584fa3bac1748f74afcb5f9486784951eb95f9624984ad1e8d3b8e24984ad1dc55f8e8b89525a9f6549273ece7d1dad5f8613e8fa8afbf264cb8e57dd89123c7a1fbc58124060fdabedd7c90df52956094812714a95f6639c954cafaf0c141b382229d2f124c74b57d5a3822082874c79321d158263a89526a6771e143bd870c95bf0e4cb23933a94cf1e0cb044a5996c6299c5b18adf06622962be9c2df2c0e542a90ed13b028541de82b82eb1fad3f9e5788fe716253c7e90e8f1f096641dabe8c7a10f3a1aaa84cc7a121315f3e27084fcaf9b0d6c1a897cb8f421b1c386576fa4024a82530d06b14c143e63c2877b0e1d24fe87c893f2ede107c7424a67868a299a78ecae5067a297a731cf1705d23f5a72cce591cc610a42178f1caf9309ac3f852e18b3e4b8412657c7aaca104abe2c58908255aae3a886ae8a2b145495f4117ac6e19ec089c11702265aac16d57c396c62b942f08b60af5b5eb435757c1aaca106253dc32114f55d968c487e126b9548ea918382931326244a055718f321c3aa8ad5712a2a5d92bdfcb5314de0cfc57457bd95162d6c0918ac2af771abcbdcd6072e1d5596306956491b3588446c551da87a5474b9157b78c1a183c26857b58a0a121abd9c6071d9d255e4ab972b8b3e4fd2892d72b224a5d6c5a757b1ab8e0d42bd7c75117015eb63a78b80af575c8cae157a9890e163abd3c7f30e955e96b918350af470ce45454a67865e299a669c2f319a55e86636842f1a315dbe87c8e809f23010cbb74e6b9cce003c7ba49619f2225847355515aae2545425890e0af3f1da496754038896500caa455cf8f42573a46cc8d90f115e76b108417082a1cccaa6579ba3f6163abccc6cf25415e5e21a8b06af2b45a42399358af2716042bc85f6ad0f5a1c583577f8a0a5ba2bbad07b1e9e12d486d576f807600fc72b4b818efa1dd43864a79892e4312194c32914f22e041968a8aaed32c1c5e885e1179d5afe53496beaecb42242599080ae4b47049005205802a4812b35c79112913bce7d782e91de54f2e7fd82e91e79446e486911b27950bc625082f086f3137c1bc46098f1e18223a6c23b0e99252e114894aac731a64b3547b9844a1ee2abdc4ad2af555f610f957ca6bf169442e494f8f2a253a0dcc03d0371102e341972483a7074c20549fb80864d7a397c72f13f510e628284390af21064011857b0915583600f83d4a403094c9005387844e4e1a3e1c78f0f854c6e112931a908f00dc4234e1f8762387a4a5c553129548fe250923eaaef03cc7cf47b9829e1ee292fc79324bd16fe3c685bea3e704648f94bc584622f12896c4f52c1941e6141912c9e4303741114b1789462c5a6fbcf212aee37da790d07920fe12cc7904aa395463c2c24a901ca45b3b7c1748f6c9787007c9164b95972a2e041978bc2962f12a4b1c4aa3892212ac788484d94c22bfc58d8b1715462134573534183764d02badc33f14d55d3e32a865b1e615d0e18b95fd0b2156de39b8382977f56dc5df83372d7a2c6a5dfcaff06762efaadbcae72d7a2d4283bc49b2b6e41dab9bc413082a1604b98c01b23215cae8928ae4ab4f163c58546858d0a569c8c14b5596aa4372b61c78d2efd363618983190486559a591cb232d862c0a194c32914c532366c6842b085a32326c6cd8d085e321253cc33f064e29e2a68c02303a25342b93cdff085e3832b26c429206d2ade5578ab71595079697f81e4ab6b1e3434886e2a5035a2c628522d9162593255cc4292501)))) (q (q (ReplayFast.packedGroup 6 0x5682a2ac0a728a925e61418978abbf1074aef52a9844e4aa24cac78313295a1687c9684ab4b1d5cad257098efe5c2205dc31d0175632631286271019631e364920aa86750cc2bd91fcb18b383c24c8e049da3397c76884a11d792d2604c91b516920a5a9eac03b27a94a7e1c9929eb18743c481358c181520c5a9abd659090a122c3d782a526ad62fea4e86b102ba400a13fd69d306210b4c0a417184fe05c28e3c2a71bc129e653c91c6a073383c6ff849d1c093e667538ecd03f236ca75dd03920690b66b2382d89c6f397476584a11d75376e02386011c6e09f46ed4f97808e3e5c7cc8600b17b14a449c57a78f2e0e744218869040e5e9ac5dc2a5063562e66d182f31b714d969b28f58b16f018c23745cf960a43ec2e758b584764dfa85fcf4d21ae128485f5433a786072ca195897b12e0d4a99dc3670705434e1c9933b06a53ab686985831d59259e4b38354b16707bc0f491ce8a2b13142618514b1630c1c1b48788b15f0e4416c58ad80ca1142c53c3830722629a34ecbe50bc22f9a125c66905d61a7412557a9802a0114bd458abb01a4642c54c55d0ab607ccc53c22313561e22ae4c7af2b91629622d83eab0db0d3c2fd4fa19f420b6a721ce43093a38ca56ccad930d9628e242858eb143149455f8bc90a522f32292c52517c614b456145258a4a14cc56355b7ab6e1542af6d17f2a5e57b40a244cbae2a132ac4fc39306a162763d09616b1370a249c25899af721ab2c4bd5671f1150ce8fe93c30b0650ca790d0ed06123c82c4ac21706ce0c6abfbc25304de0b0cbfb917eb1274c940a18591021e0c6ac48c39307d257248a5952107d6160c034836cb11f0c14183836d1e62088a858c811225642c2c46ce4d04f63e9ac45c28904fa3792c44c27d1b75173e063826f0b9e019c22c40d981aa036265fd4630b52094465f8deab10f0adc1ad588592ea06b27c4cf8906a5620eb15846687cb0f942eb4add8c5618a456e58819596137c5625823a9fa608ac3fd877035961f66d684910952108c854587bad021244254987a8e5f1cbc16c587b84f63e72c3cc4f109e60d6ac3bc1f103d6088a992c013264937ce6f9827b1ed961d66ec827d1c31132e905850709965852c39cbd517622f94a3d8a3a9f2f38a413d8f9699e333c47c758718b7607021b6c22306da5fa2c37c591063561b65588b670a5a2dc2c35c72b200d5c96b929190ad5f13c41f55615ae2a47f21dbd61509790ed61da83b6ab672d9429a8aae95b314c4299852515b132be2988533159929e6b578e13093238721dac3b514f212bc6574a79876a29e483f490b9216590291aca8b161601e451d50cb9202453c1a950858eee56ca1dbd235076e421424890cab0d3420476684232165619e0e5851ab0cb387413d8f92ab671df43c195b2b0c71ac416e815903596186358957d0359617e05880e69217242c326585d81e60af2c2dc0b11845044e08982dca38b1ab49a386cb063541bec038b0521f532be24c906e972b108c21790b896f72dec30f49538aee16042c1949d2cc11fd68e28e1b086236aa010c7f512a6197c15c8021190232ba591cb951645254e15c981d0043254c0108463309a2c1ab04c6dd0dbe3b5248ac2231566029448a49c5ac12271296fc23b2dd900b64e0822325be03540165859aace4a92c2bc5c91389577657e8b1315e22c5455095dd161561565d68bc9146e2f445e5837916ad614e087950aab431b14ad05351845e4d423fac7f505724492c28c9370b15613e1c8937b2f8d519e1f483eb24df1604a3347f580426134231984f05765c44c288a37150e117c3fa822b24de2f1ac28c2bb146e2a1c11580212e22137427892971795613e01084630576117c2ac82b914f628dcb888bd1178e26c45d646738ce62be2c26c55914f519ce5788b0d0ce62c3ac25c01d01ba591ac00c6c33001608e2278222afff47ec83a57278ea21bbab46c4291af55a0e3619822ab63181ca15558f885e385aabfcdcb096a390aa10d5b11cb941aeac78f0b2afe3c6a54dd7271b5105de3038176815308740544a7bb0962986530842d085e4142530ce8f08563a2a52cd06b14c229b419d8a9a86630cc453d8a588043008432f82b305725a34c0e80210566031c32f97ff2092381c825901f205600dcb4196f128415ffe01082b304a60b0cbff91d723de08ec9f595e4b063408c1448dfeafff197c01082b32d1a059cb17568d8f3e3c0c8f497232dc54bc615980c68043197c15c98310f3e3c0c8f49723004232be6f0968c804360c43cf865f1e061c5436291e92e461c4c15c82b3057619146578de1309a06c4412846308be4b6c57e8adb14322c345788b07070e030c117855502ae4bc455080210a860884bff52f181624bc40de81bb161e1cdc57c584d8cbe1e7c38a86c5161a297c2708b0ab0630ae432f8645306261348eb91ef04764fac5c65831995e3784c18982eb09b0ae4b5f584ba04a40842188e80b0933dc48fc56ff9d665bfaa15c5a528560942c23ce0f05e63702c22d7150909610eb87924cb0830bbc1718dfcb07f3f441759026b0074cbcc01583d80220fbac0ed81d15fa2b94c1dc337162560e69c2901e9ec73d8c13d8de6b01b0074c065039a0721b6481e51358aa61c7c3c78629071644d2c1bc227256152be36e94ae90af16c49df9500868f0d1c42b824eb06b) (q (ReplayFast.packedGroup 6 0x2c4a959c465046e059400b808503660574158826f056e0aec23081b302ba056495987130f42545496d52b39bc22e3495993b131e5005e00b92ed2b7316bc23283cca5db03cc15b801702ca08dc97682193052477a976c23701de088c15893eb06a605640b2801f25da618cb1b95238b1215ecc4e52ed846e088c0ad93eb04de005cc1480df08ca1184bbb83cf25da2d045728b2916b22d5c4c0968d1c954fee3db936d85125442976c7b72a2201eca8951f38f4209d4a1c95c30aee160cbd695ce9d9f4e0c8f99312904320841f743f18d3a2b6409497c282071ebc9b683f0802f03cc15d82b12b72063400b85fb30da1bd423092db2c1e03bc9764017856e118423295b922fe063411b82b102ca3b3caf080ef227654bc1118013002e00bc9fd952302064644a1c96990b0647b48fe92ed126a0ed45e452edab2a62a2081c46108ca5a6c15d80df25da040c5835523a8aa634cb8e8df32762548a976c9350ab6472c2d98a6706366254be94ecf88c21194adc818d046e0ac415d816506a64b6c3d080ef227654bc1119515002e37cc1b585b312821844c4e41039baa260472586071d9e4bb41ae8102ab730aec11b8165254e0ac49bf8461035a056415b815d06a61e84c7195c902b60fac96d846502da037ca8a801f29b625d4b07890f31c154563ad97b92b8a1542a6dd69b0b1e50a6b7e8b5a9b4f124c7094961836a13f4c3e8960997f06d46d384fd125a2584c3e8cbea7f7453c34289b6a6cb160cacb936c9b5f04049824975831a25d24b0cdaf12c101f6028807c9b5f20b46d5cdaf1b554a065fa85e117e548a67869031094240a2392d8692c921c920b2c4f702c93cc614382851c310c06226830089ff1164180c0a731ce3cc20b2d8f902ca08dc07983012dda494c15d82b70562156427f9229057617ec13fd69d04fe0a143fa522997a22cc4bb48bad179e2afc315834131b913fe0b282b7303a48a2180d8f909fe494c15d85fb056e03cc0b284dd0ab22e349148de104fe094c5d68bd12ed20c045c2522994f62c1a27fc2bb0bf603bc15b82b101e6059426e82372452483cb1f814902b2057c23085612bca638c6f08b8d16262c2457e8aa115b657745788b0d16221e4c11497890d76590427f8b0e93272e1c1938bb08e131c2437b845909a2029cc6c416589ee05923a6c3eb28520fa20b2c2b702ca08dcb83835282cb05942329777034206a415d82b108c2086c2b0804b2f72156427982b70bf60654acb83530d564fecc4c874d0ea25894798830b2c665f7c4c980ff31425da4b228b568657026cb97416588ca05940d480ef0ab2069c16182bb0bf605b406f832b058605b415d80df0d3a167cbb48ad90a664a0256ccaa115961784564432b98aa0cac6cb4165856211840b28219046e086cb2388d984360aec2b083672fa5059623081648b1b4d948634165b1f2086c15d85fb034206a415885610ab213cc56c804b0b6609b407f80a72e3a105cc6994550b1a519c2c085892aca536c0b286d284db17ecbb495151791059615d8219035208dc27985590ac2086c0d0801b003a059413698e306162364c744ad9857663e410c823709e615642b082b70562086c89483cd1936004400980150aee15e42bd98e32322105c56c4caf995e1a729b2cebf086243327e3c2bb0bf6037cbb48ebf1f8e431c86798df21992b662fd81a11f121df490d95b915b2544434e9769275a32bc9b24ad98bf65f0c86390cf15b23022c7cc2b1056e271ac7bd0751f1709e47c558f59dd23e6c24f8f8e8d3b1a7458558f395ca2bf45508b0b31e34c0c58758efa0ce405c1748f5e836b16ac0da56fd99e61edcb7e9512ac1f5894b0758e981fe63a2c76d02112d23c52c75c0a7082d5c7e12982c32dda483cb8f58e99e3e2f22be4c6ff0bf55a76be4969cb1cf145c20c58e590ba4454a9a58e39b7e581c55951ed8aee47b2c6cc5172f8160ae39595b892eb012c4ba55bd854e56f2ae4d6472b915bf6029807cac5b0ba40075413869229d4952867f2df901f603e803728255726c15960728b957161c182dd0e6d4ace2fd8b8d1bc22c245838afd1622636c95954af89fa56bca57892ca0d309e47c74df38a1a5c725cacb95085241a265fc2eb197d369e7358df3105a369a1ddcc350776316a9fdce252b920fa42c19596a23b389415698072c5942068408e9d1da610ac7665081a102421c21690dea10310c4217908082330464053851322393e8e8278f1703be3a324accfa32db925569bd895481e3439c3db95112a2625649fd95c501e212e440998d88d37166c34d58e1a36217eac6fc74125d93fce7f982eb21396376114813eb1b72c4430c8b14b1b343445c98ec28d371b6434d4e4d9c9a0bcc6e749598f6e2564a8958d791ea1cdcb0d848c9f4709e47d158d582ba06b2807cf5705d2403a39ec6470e79634e2898414b1a35ab44c084311c9538be7ad842f1cc13846775842f1ca1369e7178da69b57386c70884291b55058e9978162b19f1a3cb2e58af845a08bc503545db15e5172c4fc38f313d2af639b830722bd294655e8a50b19b126c80e4dfb9c920bac6fd5373a542254c9c840e5845e4dcc07257c9850a0a1c72249798b3e25e2b84c7cb000e02028cfc41d233d2c5e26e8b168c7f18fcbe4463d8eea5c22241c1cf09050f9631e83e4b197197cac555a18f42) (ReplayFast.packedGroup 6 0x38c07087930c521ae4271814f012e2424471935d0c06003c406871b02c9025e45c820d012e12eaabbc965202a55dc6fe923929bd55de95b925aa473167c144923909994ade4b290150b3e09040b68001018e3fd4aaa8dfd00c64a849c885770b02174cb3092b706923c2480b82bd007e19147d88e7f0c0e003c5bd846f1fd555862cf92392b1155562cf828900a630eaa92d25b1bf94ade0ce92b6aa435c2440c54df818e3fd24b2ce7f254637f412d800f202d096e2e594df04e24a744b2806b04b611eaa6fd01729b620c443d865f2a764acc7f5496592ca0e849d14965a27e405c2d2824105624a744b280991f61259600e801b0022037c42389651fd5536e14d91a2a7cf172488651a3aa6a3ec2053c0a7234549362d686ff27ce4932a46d7c100461f22340c7890dde4c1c3404c239846269a162cb7f018e0b12a14d25b0041507601082bc932719ecc5f9482863f264c18f53e78eaa1d3cb879688a7af0acc94e539d8f2a1b8a99fd5bf31454bae028827b18753c8679095e4927f24fc5e452d5879a44a42bb983ca56716bc2f544c7a1f6601c32084c71c4949ce21a9252a4c354b40cf9204a48f5b2c1e45233aa0a1d728fac03b27ae54fa8f9d1b525d6217274cd71d03ed01b610e806c8c7718ec74c44cf899e088a4acd6dd050e25628cfd1fb076943f6c478112a1ef15ec2bb94dea1a723d49bd933ea0bf0ecc919505b837a49824b1d7e905be008c4b150018576023a7ffc5650f4a119a7f8d39f17893fb696d84f70eb61c4a7e3c22d09c61ae41a19440988318a46204eefad7221b43ef88a12ac203a24d7d6131ddd25964b282bb01e626bcb6b4f45abfa0c5433d83d48533181c14c4eb9a28e610a751d8492d7d3a86b1a95f09d275fcc96a84d299df3fc494a4cddacde3ae266ac25718da59ec66e4cbf885e10847514ca3a1fa40848208491208d22b62e488ac8cb71c1c32d85fa991b150c9b54c718f120c1cae94115a3f647f408a81ae987700d4b27498f8352496a045c015003a022a4b1c05f01b9175e26085d6928b2b342958abe91672b245068ac111662aea46cc30b04e118ee6518cbf1d4118565878b0b0a522a822e6cb151616149c587458d851236aa2a6c07f23ea51e213bc789061609da295c5370a562b1a22bc5cd08ad13165658bb917ea4d2c5fe435995962b142718a52865f3a4c82d842920bd099e78f85590b1d08de2628dbe84671d7490d9524819f16ec133407d9dca50f43ae4017aaaa17a2000c0f300fa033c15d8017304a5f24067800100f9005e067807d0466335406782bb046e087c03e90d3000308cc00b81d901be07d4a4b8257187622dc5968c8d000101f60678391072608cc998838f057601f40ce819f291a17ec5c693e719de34741758b6280fb033c03e982505760cbc2a6407d819e0b0c129838f04661e141c8839326623e2436a854d06b200240b680df2736095c0da807c8a9b08cc0678393071e18549ce8b8d1a2e34742cd80cf058630e40b680df2d1508ce11980cf043e08dc07981ac8467033c00b821b046503c64b181ae819f03cc15d80f10bf6005c2a680cf128a06c2067c237002e0aec078898f0a9a033c2a780f1057649ac2fd95e1046e618c380898f019e005c0b680df178a4dfc8ef970d303e36fc2c781b5285116165b98b750c322d9a067c017019a033c4b192a68a9b03c415d832f89ee17ea078c0f301e104b624b904281e30cbc00b80f1025a25142a686aa865f04b400b80f1046e0aec077858521ee475c8cc871305620adcaf28b8d065e0e049d68de125da41322c2c017046e153e0c6924683fb29ec5e4412d802e03c409d823701de07f2078c017046e23640d8937f035a2f14078854f087610dc31d897481e323642c681b12bc2005c5e28237035a056c8f992a726fe150cb188c712792326c9df85970af6618c09684612a4215341a7816d0576037c15880f10b0a3ace5b28b610c322d5a078d3fb01e104b600b81d902da55dc538812c98e308dc46c937f08c24a9c00b8bc50a8658c42c687a10a9a06c431d8c710de25f1c025988498e308dc0d681592bc22504a2e823726fe06b4a90816d01be536a46cc4f70b1b08dc2c681ad03620e84939412d9e863ffc096458d802e163490782338ab208ca2c6c195002e08dc1bd835301de088c0f980d3002e072c0e282b107020aec2b090e701de1aac11b80df09e6118446c963131223acc1e68c9b0b2e3f1c638858d2f861a749fd853116293ace8cf826c98e3425471a90c71e8a400417487b4865f2c2c5f38b87065e3aca551caa318e13ace5858b350d3a3fb45c34dad86265e6495b43bb8b66585a0b2c5a525062e4a00bc0f31b5a059400b8009043e08dc0b682bb01be5074a1b939b04ae434c0da85fb0daa01f603e84a91d6501f612b8043058601f41dd50d383663f7638091ed23193ace161882d18b536b60798dac9d2f0e3c8694dad846e005c0b2821f036650741c9838f21a60d4ca2d92da802f03cc00b4cbf9b5a3a5a4b0c7131fba1aba042cddd1d6661ec1429818802f08dc00b8165233247bc04281b302b20aec959926b1b7e17ec0ae971323ae06c49cd979301be54bc16e801305620adc232846125b6105cb079515294214842a8873b12c2377465f8bc92d1e3acaa8ac9c90e9e451a4b0cb0b12c22c1a976cb0d09be))) (q (ReplayFast.packedGroup 6 0x14a482d514381b65baa896c21726c9441611c94129d9f13cc767436d8f020db27aed45b1eb9427e000912c9e831e747a050158f064052033c06728e901b63c1806c881f0ef47c8436f81aa103a0e8c1d106dd18f63c0863c8df716b437d4fe787265f6a7afc39326ad390eafe98c0804b0094c494b7b886e608a4e2c7571389254e2d18b7a849716a41254683ad02390a1b6c68306d9161e2c389529ebb60d48e54f59a70a3a027a9d80f265d3d0639596569e6b1c7c51f4f298e3e5b0a78dc3711dd93bd602491049ddb3f9c5724ed18f261e3c5fe4a01844a089c1148a009ccb3b44732814709363b0a732c4990966396a608c4991b912f06245903e89af135c26a85d107d92ef65de87970f2230425decbbd0f1e2f026e9c2f3211131264f090be972347a47818610856b00e41e2887d0fda528c005812e828f3d7c5c88f291cca46cc15a8f5d1892051c6e942b59ebe2e447948e6523660ad414482871ba63c6c776925b074255da776cb911e523bb47af85a31cca10bc1e288732256584a776cb9100863ca20a3c27b050a3bb4a758f1a8113014401b85a32a720a0c2dd8873193a553c0448475220e192411581471c4d16562ca91429aef112caa44b919aee10d47a0843b1eb23d7c7328b91295a21d26bbd3bb0bc52e462f18c491ba616bc15a827b0bd63bb22f1ce650bc6374c5c88f41187710d49874b919ebe2e445c9881522f620643e98811226200ec7ae859f25712e462f18dd301e62e4243ac42901362e4c43a915a9723178c6e98f5d04fa62dc77648758c0a10a48fa852f02c9178e7af8f5d0b32399401880730bc63c6c14584cd1022206440a912f22621f4c8bd88752be23cd45c881f9213e332a43acf5d099a20548bd88190fa620448988e650bc63c6c1458599006201cc7a9817d2be22e422f1c59900620a2426688111032205489887d322f6178caf88f348bc7166461d446f885e168ca0f42b59ebe3bd430385e31e5211bc15a8dd30c8a15a42178e648bc73bd47328f5f0cbe3d74303846f1ebe0ad46e986450ad248e421496171e6911beaa982b50512374a15acc491eba0ad40318eed0c8a09f42cf8a5d11e2206ca9f8e64856b11bc79a8f09056911be15d85e310ea11bc7944875a70a31247ae827d25e23bb22f1cd772c450ad6794804318923d742cf8645056a5caca1242b58c8a31247ae8f290b720f5c2cf82bb050e09f478d8eed00c650e4b11953b10ea1ec42f186d5011e4a6c15a819109b20aec2319854ac473ca4732842f1ebd585e6bf8f40aaa7197c7ae54ebaaa6197ca7555539ebe197c77a8e65013216941d08c491ba617ac15e85af01be3ca42178846a9d73bd47af829b1892374c73294ad2a6a20c4959887b1e5210bc48852fb8002621a61dc31d0f8f0a240298035187609343e381f9247208ac408879325f65cd27a5c06322cd0ad615a83492721312662493a71e513126aa9865f0bf649ac079808f01163d4c7a58f5f189239927a5c3bd1e6a261c8fd8f4b283253aaaa9c65f0bf6505607984f7011d31260799757011e3ca4b118f5d0cbe11ecaa98c49087e3d042008fe1112a50544199616ac4710bc8d9953b04fa21cc77691312e32034421f84011e81585e15e9613853654d477a55f19afe3d0495cc4290c0a388c04d91f502ca100c21d852f1eb13e8617180968e5f23d47d092b90e5d5786278955ca7ef014c9fb8cca9c6f156471b4f3988523ce2aeec435277508de33c8236a23b3894c0396f922391e9e3d382b52e4943c687898c320a543c68789041093a4082878d0f109324072ae9c79f0e2157263d2936aab8b1ddc3be87830d0155de00082bc988b31146cb5139850644e4713552589f659625d4c00101a6119a5c8cdd32aaa3cd2082cc0517522e440828c02a9c30004bb954dfa7da480aa6dc279050e63d277fc2ed05c63be42488efea72b10a48ab809b27294c2e412930aa6a74fb491e52b7850e5b42913c2c3187222dc41651a39c1e0bac6f850fda5c643f28b0c03b184122ae30388ab2301421601d827d12ad405e2c78be6890b000424584852416022c9bf48d98efa1ddc90088d8a02b1ddc183945ca023199ca704181829e0894294905b024a0602805d1e91e065eaa7fed08509a53fd6109821d035d3fae011801322d53f6e8f683ec9f6310bcb114f7780c63c2602391669cff17ec91380209bfb16a401a82ef050a093a682c03305e60a243f347d1a8f250949f18ccb0fa23582681c0f326a5096e1598a84812f096c7bb809704f209ec13e8fdb1bfa4054c6580f3011e197c8059017033a61b49d385a51e120af47f5803f09560a6c1e388732256468c73f4097812e3fac80b91b31cfd259621f8466812f39fc4b28097261e37f24b2d017001e16944b2881522f62044898843508763ff4808809b227a47d4297972e812f25944089131007620643e9881522f6405c2d28e231ffa35fc7fa8d051a06025c9dd9014812f025c91c49659cfe2e4c80b48b9808a067cb1e48ad80de22b212dd017117237f412d8e7e897717ec908808e84b712ec80a800f04b512ee80b88b91bfa12ec26688112256536c73f48b9a02e12ec1588fb1053662dc7f58e7f085e54ec8b0953489774adca92957712ca40546828d031cfe537c04bc4cd102244bc14480350b3e0ebc2dc805300f607e4aaa93e31996) (q (ReplayFast.packedGroup 6 0x144c38829f053a133440891071c4e44bc00b83851aca35fc6a783af2aaa01ec9f180a1029a08ac3f142d18242003417382d1081e0e5462a80351b2e31141268121002e44a440a917b05ce005c20e86210e8210ec6c4440f85ce0b0c92d910302da32dc68191d511b6351c6b78811075e170c62293b9101a19a467e42d185ce0b4492d81a91d2d0b46161827d001a103c61482d1185a4c0440a917b18ae30cc00b942f29ce3142168c03b058609f4a1b8c3527fa20548bd801706be315c628942f18650a061688c5e816f34d44ad400d801a285c00b8049008e02da090c2e70b3e4fca05bc3950c8a0b9c1618d971976367c2cf940f2601003650b8645002e0124023802f002a004c1c8839308c6117c2d28395049a204440c881522621f4c8bd85750c0e46042f282e1016e0034140812118bd00360068016850303ec1ca85a5049a20548bd918110220b9c00b800b0cda0f3c140466d85860ebc02d923910a230a22f2c01300220b0c2c186630b120fb475a8417050115d61ca85a5049a20548bd88190fa6204489882e7002e319c6758c331c46339491c8d7f19c50e5617382c304fa09ec62a42e7a39a56e400b42d385e615d2168ccb310ea32a2166c435002d04c60b981df02610a3e5008a0b14a10a0669e8d4b085231d212bc1ab281104867118ca8816f31a40078cfe813f16ac01e824d103221ec499842f102a45ec3e988112256563435089c2802f02dc04f8c89016e005c04f8c55116e095c01e8121196e50dc8818cfd2a1e345c1718fc91022206440a912b0fa645ec7f28d97291e33acac686a12369048612b803d013e02dc61282c31fca365c62295851b3650ec67e82e901f65194a47942b2a6e4a1c4088ecd1b121e3c41e945305a6543c68b91e705f2249c40f82d1059a18ac336938c813f095c04f812105020a3c4c78009058609f48d98efb095632ea147c121002e095c161827d2366315a140c09f002e440c62b82c304fa0b9c090c09f002e0a3c8818c28813f027c636809f016e543c12b91b31a31027e05b950f013e000412b9431024223c440d94608243191416185bb04ae16741c9838f0bca1b545c6409f87260e3c8fc401784ae00dc05b82c307260e3c45b8017013e2cb46448c9118d20bac14092372d2a309c6364017872a000406f8257016e22dc090840f002d0e5612b80b7116e04840398395081f0b0c2dd8051071e25e2090c2c300a200dc1d6827b081e038ca9f8ceb1fca365c4088819102a02642fc912b10a21f4c8bd80b902421ffa207c2c304f633ac7f2958c802f01cc161950f04ae0e4c1c7801714b6489a1cac2c304a60e541c7941c802f014401b859d0b76005a0b8c001274502de12b85ab008602dc32f8a17143e5bdc126881711ce206443d8811107a285420782e702e11a8611387fe85cf46cc12b4171a86e095c1618385165a32446148c6918da5504175866905ce05c400486a118fa31d46428c6303ea4652207d437081d1ffe21791812a6a4d144e1885d0a6a1e3c91787ff22e9103e0b696f704ae17648d982570b560b0c1c9838f165a32446148c6918da0bacb4582f9167e08bc2074a1f872a0e3cc2e4a178726424c0009430942b095c32f85ab274a0b0ca1880df105a315a237c60712a5103e1c98395071e2c9c59f8cdd168d02de9d28257081e0a3c1c98395071e02dcb7b8a1508de191415e8001212511be161827b186611bc62b40b799aa02dc50ac0df239902de2ec821f042a0e4c1c7831d313e00040d68a17142a13743858a1f2e02510c05b4cd5871e0e5432f82bd0002037c1c991f904ae5e8466a51658b96580a8adc2f305d639543588e74a243549c38a5111a2223b7286bc7972c1542ce36d828b28f142be0918abea15b551409750118852455a7fdc5e1162931266c1858e93c331244f084b30936431279ecdf72af62c5c25890d68a270714289950721e93b3612b84ab001127d64fa8a0c8a9b014c2a64ec78a0a10dcb32948c9d7f10dc079915d28053ad61d792688d43168425787410d413aa618495e49c5b16340054d5d926a2f22610d281161d0a8e31582a293171e4c4c54b95a3b206e48578c20908f486ca7c40f9803a00548b3404f8132168c1d6860703ba076c018916512a62444423878f10e6038489595350c561944484820d01f2013c428443988724efa49ec5a5275622ba49dc0a501b2105a2b7c41d0ade494c730456f801635fc754841d261e36d40299777193644a41e68ed51d7e004c00a85790af610e4179841723f63b3421f84b711b604ce4088817225e239c1f1856f12750036b3184168017002c21084291d3a00342d2813306be3982099c41d0ab23b1c09993c91da904ce17988db095a04cc40c8ebf0fd623049878db502ea24f407d8e7b091212dc2744575807e4c04a908cc2801b002c21284291d99002e75a84312166002c9258eb5086242cc00685592159003675a8b95083a10c48598f3d261e38b40058175279242ec25682f314dd002e75a8b95083a4c3c75a843121662e541af8eb5086242cc2ac8eb5172a10c48598e2d1e7a1694018816d1aba42b495391df279242ec25691d50aea4294005800d000e3fec244855d22413fee79e8ffb279603ec96e4667a7de11f2099c81711ce206401f82f30cce04cc8084fdfa86e3f7a43ac5a510e910262d18408a0b7) (ReplayFast.packedGroup 6 0x116c35d95171f6a188447d881b0af60b6ca7d921b08ca439c7e48cd50f923c842608023003a3be406e82a51bc2093235dcb5b170e2f9c5d88bd517c62f945ce86bb0f2a4d8a7e4cfe32a2e39947da8fc926da4a1a26dc5490f3a16c43ae872d24363b941e585af0af615dc1c084652416442c04881450476008c085845b086a15945058ce309b61374930931d054a390c6f08b0b0c2a19ca7f1d8c51c110fb622d83ec9a63537401a8d309f93545c7da81649f4b0c0c2054f2188b6509a77cccd518ce158cadf4eef9cda3f8a766d6d1256e41a2763c279050e3e92736c279050e39b275cceb9104610bc7f14eb984f20a1c736842f1f493aa6728827d1cc100260048ec69d2f00247544dbf80124482507c009141d08de00482369b3f0024ae24d9b801248722cac0090b29365e00494729b270024c5944cf8012133a053c009014d362600498268d0300243404d6f80123c826b2c009249935660048ffc9aa7002480549638012258a6a7c0092919352e0048eb8898f00242634c71801231c2410c0091041351e00490fc9a7b0024beb42ff80120bfa13bc00904ed1c2600487089a6b0024c4c454f8012153a690c0092bd5347600498289a330024c3f4d1780125452689c0092b790b6600482d899ff0024c584cfd80125c5a67dc00931c11456004851499db0024c554ceb80125852265c00909953396004987699c70024af64b7b80122dea66ec00930a5336e004972699ab0024c2249c58012271248ac009122900b6004802c999f0024c164cbb80125f5265bc0092fb11bee00486fa956700245594cb380125fa2654c0093019328600497c099230024b2341f3801207ca644c0092f6d32160048dbe98fb0024ab24c7980125f1a63ac0092f7131b6004979c98d30024bd54c6780124afa631c0092d21317e004959498b70024ad24c57801257ba62ac0092a8d064e004819298a30024ab64c458012578a61cc0092b8530d6004954c89a300242684c3380125792616c009273130a600490ec938300244e046ef80121bba09ec0090279309e0048fee8f9300243e44c25801245020d3c009034d2e0e00492e681670024059491d801224725a3c0092c612cfe004950a965b00246674b2780125c52578c0092e1d2a5e004914a950300249324a6d801254ba52dc00922b12956004952694a300248e849e38012278a519c00925c5251e0048946943f00248e74929801224a250bc0092361285600491469417002489d478980121e22111c0090445282615396ce94030024acc421b8962086a4fed1fb12ef0024b03971492b70b8c1768f0491e30bb477c448380464c1c3568483083522de177814691370024be9802330951fbeaac85a5049a1fbc9af4851a2ee54e226dc009107a136c111966907d920f610e9654903f02444fe8a3d141a542451f47ff808a442a16bd211069a1b1c3d084f717061c4484c82d713911e161178629018a3bbc4d34781afce2bf23bdc3a703320d6a350c59f30e119b61a1943e8bcb155c062820c8bc7089c1148a81000228ca2e1caa3179115d600482311411103e0ec840f152e2954536440f824604945b3439580125eea1c9c44b28cd0e4600484c113c50e3e1ae8e9a870b011c68142e7801200040d2926485a312a42558146859b12d46e742b5885a077c15a42c380125f64355429f8cbe4aca140c96527c5095e2d1842127d22432127c27d270909260049702843f52f4408421b895e051a10ac5412cc90796153929c83870124a5f414d83b20cd409181e5038504d601d85a523e504862dd9138802f178c24a8f9d25d638ea006c523160e2c2456d8b0b162a2b945788af9113658e458785431541002600b82e7001a048409a812105ce0034161821b043e053410a81ab2a1e502468b8ca11872167cac4805110321f2c4bb85590011086e1248016826b4f2487c412185ce003400b8121026a43e2090c0170242086c124d41b261d086e10d814d05ce0034a87821f042a06aca048ca11a3a12cc585421b802e04d6a0d9776824305340068017043e085468981350242086c9d7825682430534659800d05ce005c1c8877b07261e14b5290f918a2048435182da826b053465982e7001a005c3bd8785026a5a9487c8c512876048209ac017043616c4a7793af026a314210dc14d19660b9c6c4800d1a2634846c9414d802e506c929400d829a0034a1d8017292e0b9c9d79777072a31549f28c2d186a30a420e859f05d2093c40c87d31866005ca4b8c2d07220e3c8da81d903be5134628414d801a50ec00b93c9026b005cbbb82c304f6525c09082cd050232ea090c0172eee048426688190fa6107401a813519f631a40ef91b519b504d62668811114a005cbbb8135086a005c2d88c85221200543c0821b18f2147c7d68c7d0936527a09ac0fb05d2133440c87eb0b3e005c2d89109002a5ddc01a82c300a21e0410d8e1f059a356428f81df1f5a04d424d8d528243107401a82c304f6005ca4b82e7196e33f464482e9049220643e981211b12077c8da8cea82434f2400b400d801a0b4416182e71b3609f40908c5b24b6440c00081471a0650c46a786452ac104866cf81210c0e33b2090cc9102420534676412185ce366c161827d099a20548bd88190fa6204489880350242005c43a8e230876364a0a6c2c302420b9c6cd803504fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d6a26bc2310a8611ac291838101a607d40d89783063a057426b83750b2619cc325858f079a4eec4ec8f9e8c971c049f695631f3d135e0fa82310a8611ac034838101a600049d686ab218a326c2c7901717d22f8451d965f16b501a62a1838100d2135c0fa97852f0605745d88bb317762ed45be864b06ea2e5a034c06909af0e8424744d593820faa247c1f5036111ae9e192a7168d00b6118802d09a901a62a1806908d6057c26c9313318e5e12235c46b063a150c1c0962706ea0b5c24740698a860e0411884d72c4e1e841ba8cbb00ca056c0348d1889af11ac8658543005a27b4000808b0ab61f22016c15f003e08c4bc18d19027204ec0f5806901b200b426b8583241513560af84d509b21b24242446b8a86148c1c086bb2c4e0dd416b8bb117662ed45be8b9708d64e044668861266a2d3a3a6ceb91d991aee2a1801f0462057c8cc9377027204ec48e89b501b2135c90585830d9257a2356c68725951a4e93586c12ba5136e0af823b0896113c767822289a70ac459a4105820a2d9a16dc7890e5631e213bc78f255908ce6148c3883af36bc3cd824880fb197c7ee402b8f3a01f401584631b5e1bb4b6c816b8ea21e22015c07d05b608cc884827709a610d4232801f2b42005400986a300560ddc1c085490f3a60ac22d856303ae05ac4af8cda82d7007c00a80c90022587c3a882230d0205acb4c8f7089a708cc16d8277003e1e7438a84351722263213bc07d06ee08cc16d9109002a032400886a30056007c2a4837d0f3a1c0c378856508b610d410782111a5a3eb467c874d06a23f9c18d87512d3209da1e5c5a525060932119c07d05b61e741198af10d590d5673a8e871d062cf473442338a9208cc03e82db0ec2116cb39878309a61e742b2823b292e118c1be93af23da34d4b1790e705360a9c89396bf1efe3e7c703889f00a21a82119c07d292e116c23182db08ca007c1c0837d0f3a107439d93af1b3e4b4435693071a6a00bc578867b054e625c18a91c7171a2c2c4d08e6315b204a43f78ef083832ec451d965d17cd01f616d879d2212005403e8ee50d2501f61c084db046602442a483cb06aa4e9c294879d05b6442400a801321ce119400f837d06ee3b943ae94fb29ee2cfc0eb87291696116c03e8463038213c42fd41c187960054008816b03810f2e35d89e12d66051a0e0c5c90b9616d42b184f904461c2cb0f8ea305361ef4a8b92290b4a3044029827b03810d561bb835507020b6c88480151e82004c0eb85490f3a1d74bd7923305b6119400f94f729f64424009801104660df422d85630fe20d421aac38104663d041be835507951a4e3ce956f0f910d5626d82db221200bc00a83d3070208cc048846506fa0a3c00f85490f3a116c77294fb29ee1f2459f85b50a5254442cf8289296a2044409912f0f621a4cb8c874d0f5e0d5453987bc8d27544414495131166509466295e72aa908ce26d82db08ca007c2a4837d0f3a10740b6823b0056118c22d84350aca525488483d31dca1d74a7d94f709e60054396874d200e2cfc2948c2104661a4ca8995552a211a4e873873b16c65f0c3f2869304a2204440a912b22f60af4b53829b04d624349af8353171a40ea610c549282d136e16d85490f3a136c0158463292a44243ae94fb002a1cb459f85fb0d3a54445ad47e5828e42ec76a90e10fca433a608cf7d1cd23b747bd87e51f011ef63de814713ab0ba404b47bd85d63b9a26dc46509b617641be846308b64494c3944db8a921e743ae846306fa0e0439682db08ca007ca7b85b50e3253ec772841d0e760a3c048910916b62ec45618b9d15162f944ea8015066a048c59f814709b649fca8890670cd2167c3de47f18e4e007ca8296af1fce35bc3f84b4b8b9659443d7980b0422159438584f886c706ec1b149a9a2b63a4240fd8e51ba914a68e181471822373226dcbb117c644045ce43cbad7e2d8c5ad8aaf16be2d2c5a78a6b0f2a0494c5e42db8b62136c1e585af086a0b6c294837d212600ac1a945298b5e16c41e584db086a0b6c2a4837d0f3a53ec90d8ee50a523354c3c8f208a530df439d841d08ca1e742a483810b623b9490d84db08c6116c2d783cb086a0b6c00f80a9138e0c74294831b2e3262dc9ac881f02da00ac4d095110f6e5554a8949a1af8620f65118b59169e51ec5b0481f863a0d6c36a883d103e22cc5ae8aaf16b22d3c5b089a914d522cea8887b703f2544a41ecb5b246a1eda294c31d06fa15243ce875d0e5a0e0438c94fb24363b942bd857708ca107439d82bf05be43dc04582ad107a26840158c21051e399440f88b30a522b94c788afc8a535ab429481df176a2fccbd38a8e93435b9473289a111672a8445981351ba92686b3b8e4315fa26845da4e4384520e64b14886d10ca21ac3ef8859120a0d8c5d18a2d17364a2457c4c2197622f545618a3b17ca2f8454589a9829e312a35dc9e1217e051c24c8f4285b7116c231854906fa1e743ae872d29f6486c772857b0aee119400f923305b602a44d48e4306323354c0e96e500ce32cc11d85632c5e278478942db8f3a1524919845b08c60df43ae872d070253ec90d8ee50af615dc232841d0e760b6c5c686bb2a2e3ed477c8fc91cca55ac9439511184214a456c4fc999aa1f24af492049df30df42a4879d0eba1cb42cb873b083a48cc5c68ee508c6) (ReplayFast.packedGroup 6 0x359c2009119112a44c43ea881b10e64f1ca3292f929250b0e9d38d3b083a324c2aa8d9524b605b41618d87094651fc9c942c3931e529c68f814705da54da118cc93046234ec21d84351b2a359c43a827d058508c620e8c930b4a08c46ca84371d62359a118d2c5192616945c9827d050e336468f925b285a05b40a3821b0569058e62e8c93046234ec21781631b3a197c92d847b08ce1e8400692db04760b64c5684532efa3f840af909f18be629a16cc47b24b615544c38bca82c7317464982311a7610bc10587650aaa4b145c9946504fa0a1c66c8d1f00c64bd44c783a1028e2eb4174963b012e291c8d08162814f02940534231992600ec2d293b51b3a08c46b38d7f1aa209b4161d8b719b109b62dc85570aaa09f402d824d29ca0f8a118d3b51b3a324c2ab8401112a206cc5b8b9304fa33620fec77d06da0c5a0ebc4f323ca4cb411d87a1185a4b6a0e3c00123f1070654a833f177504eea7182a7142d04e69c28dfe81a7075c3554017a94e39fa006c1c10276034c00681fd2252004c1e68579083243ec22f80012de500360e0845f000208c4069800d09e615840fe81ed0ab204e427b838103ee0dd41bd81c70d56099c1369665083254344b8800d070213dc35581c108be07f409c80d300021a74a88801684db04e4000823101a60034279856103fa07b41c084f70d56072613380ff1791070600080d308ce0acc1c08139001a156411881f70392034c000826d074213dc35581a909e615840fe81ed02da0704133852922520f3464d80110b2e5c949d692eb1f390706006838109ee09b418e800109e613749d681c084db04e40068559046207dc0fe80d31d320004279856103da13dc1c0920f261e1aac1338d5c83db2d1c66a845508ce18dc0f641fd801a156409c8ff8838307045f041ed8f0e572c24341c58db6202473b413b801a156400684f3046204ec10c845309a904ee09c823103ee00342b084f3070207240e5813b07d2470454b413b88be04e410b8231001a158427983810392072c65d80650356034c0089129168e0e4c27b86ab2b163c7c5e4869d0e4904e60f4800d0ab2003462a813b027213cc069801f038a09b40fe81ed0e6614720fec231001a13cc136813b02723154000801f01b2034c929818f09ee119c2b08631122a07f2136c001003e034c00684f3027204ec62a81c51276146c0f6925309ee07f649a985483db04e409d8001003e003462a80d901a6494c0d0819f070208c41b98467004230a43d341c5a3fa50cc2c4893a83170ab4bb941059c92555484e40f1934e5844a8140dd89fa24b4214842f0926418a040c22f2ddd00b611082c2802f2d4c5b38b7516e2289c2c29350801b0dec006802d0322005c0f98081002200048ae80d301ba4d0c15e40dd8002117c15980dc810308c40068001002e07b4540402d801a08c4016821d00be06bc09d9166805b003400b808101e208c40d782170d76062c947815d0a862d1c01680d300020dec1ba82d917520acc32f939122ba2a0420a81c51b8e5a0c0828aa301aa536c5724105863e041401390f306a907168e58b8d2f52170c879835522e5062e118800d002e020407881af02ba034c000845f0316004c2a1837b057a41bc1fb84188317005c0409167001903565518eff05c650047804081803e004400d815b19ca45e200bc02d001a034c1188001003e1594a8092db1ffe1ddc3bc808101aa004400d806500c645e49c18017228a2e3465181fc81ab0034069823100023ffc04080d525ee03c600f813b031615d206ac231003e087402f80d501e10206118800d033a15f4006819d0462034c0008fff25b657240168381141e0714040844b21ea4e0c2bc858912e21a9cbcd8bc90d3a4202040c00d033a034c96d95c9005a020449a826c810300340c880d3046200042b28a0f038a400c18e87770f164b6cae49501005a01cc1c080c91f1224d4129976901020dbc1468b1b15fe286c58e8b192e0208bc09f88690eda246cada436f905221ac1cd8bac81030e04069800115ca2d445128b69051a209c4a6402d801a034c987400d81a608c4006802d0102494cbc291df1fe215dc62b4081846200342b2877501a600047ff802d08964a4c96d95010702607449a8bd3175a2f346048bc90a4e5b82034cf95010100b60068bc5001a4e0c069823100023ffc2b2877925b654041c0801f027204ec92986ab01b2005c1da802d0a9e06ca016c0d324a64b6c0ae818d164607f200bc13b003e04e406c845904624f0c289836f0afe088a006c543005a135c118854308d60e0406980010b2601a43d08375091e07d4bc192a702b632ec006845f002e50641108cb70c825dca00bd129079a5ddc9dd80130af22504687400d80d20dd4247823107020b5c0fa92a705b25e0c18e86d50b26135c2a1846b01a605b45d4864b0b1e0f349dd90e70aee165c4a097e52ac624dc006801727f65a54771464b8442196465b40698b26135c03483970a86148c1c080d30462000400f93ad0ce60574c0e97831a32192c09c813b13de036426f8795166e2f5c51e8beb135e2f2a339c397275a2e3432584df17e228f45f5822f1e51192e5fa8a4317fa08bc3c8839d259a48222c9c0690a86148c1c08be917c22f8c38f859317d20e5cc0e93ad08d9164e0348001147608bc1c08be906ea0b5c5ce8b872716)) (q (ReplayFast.packedGroup 6 0x15549dd930f193635c435d8c4688d72224442881b223e5d2c46d9253195910161aa8d25043e09740b18405086234bc2738d290a0a11acb2c8cf488d7058c12e821f06aa349420284e71a5210c46978ce10a9e2044895934506ba11ac40b88e70a0a37ac30c85570aa62db422f8b7688d70bac235454fa4b20bac2398cf489cf10c4697803b0aa65d2c33388a7127a329445e82eb05de33d4685810f23c218f480a8d2b09ce1b5436c8d330cb617ec32a878889cf15542734405807616842028d292e962ab445788a91a5e20cc3ea881b22f610dc92c82eb05de342c1d08bad19c221749a28cef236910162028d2f2e92234c47b942f19c110162a984370a0a2f321aac21f02c609742d085570aaa10a420088951122206c45f88d32e920d5469785591a564964202911887ff116c60b435588520ffc1aa44058d22139a1ffc43b17910d562148557080222444699749223e5d2c6b685570802225440d87d5085200ec46d93c7196a076477a421f84ba058c2ab83ff06aa087c2a797611a5e494c21a87331ab5087e1aa83ff04ba058c2028575043e0d7c08887611a4a10dca2b85f32f6a162433e9531265a4c923b0c5570e67100444a881b0b425d5210fc5750ce612b42ab8ca508765c3421c930f2ee232ac626821f099919ce2ab8d2b0876494c21c8cb11aae087c46d45758b4212a42ba84371d62355a2bac4a9096a32c408883bd0b42155c2ad85752232355c28296650f9115d62ab873b0d3207d42a8976d24b2087c6ab44058aea101401e84a91ad610bcba345758876494c64d8673095a35aa202cd2b092634a21aac55906a907c62ab85552b5507ae02281f103d6287c9e94355880a0ffc0b1825d0b4234bc1aa803d085e5d1c6b68575085e00f475883c51ab621cc08c912f05b23512392c429085e3492202c3ff04ba058c20286990ab21c062ab9259102244bc89884010e02356a202c3ff02c609742d08557080a156465a88db223220446ad912f0e0310d46bf95dd261e35146c593e318a51aee6658d408ce732d48dd8cac880b155c1af92732232356a1ffc16304ba16842ab8741095e126425983ff07c634a46569273223235521ffc4a5095e1d042d085572ebe34ac92984352232355a1f1c25d0862058c3a085230b42155c1f183ff0ce6329c6bf84048ce7155c93994950af6325488c8d3e87ff15546918ca50232130421e93c31e82303a1f1c7410b420ffc65284310e82155c2aa83e31a66632c68582ef24b24a1c408856d2f010f8e01d85a10aaa09b4663867319960f8c61e4673910645ec9af8ce087ff155c1ff843524e657749878cb91bea30ba1ffc55707fe101688c8caa87ff4e6c2ab803b2232357c1368cc907c637d462143e381e6508a12ec1630aae154c2aa825d1a6e10146c086730d76363c24c84b31aea32f4a4a92732736494c2bd8d631b32107464a809b07fe353444685b9107e0f8c665804d23e2316235dc1630aae10ec9df92532e1a44a49878c9b0af632f46cc801518b235d48fd9753098220446c28d4c8ce710146c0825d1a6e19cc6a68d7f1ac61aec04d81630aae154c213848f07fe32f44488049223e4424ba5857b2eb119ce3398d99080a360412e8d3702c6155c2ac8d8f0e02358c21a9273197a0bcc9878c5927c65394a6e470182c6155c2a985550136109c24783ff197a2244446911f11a620fcba5853b199635d40ec88b918b1123e04d85570aa6123a339c25d1a6e155c2a9939b0b5e32f49df8d8f2bba358c04d848f884e5cec289440584ba34dc0b187010ce635342028c590e4a366442585af091e358a392c5550db252949e7440584ba34dc38086731a9a058c2ab855500a610141ee8d63110a10d445f84e709d21b640ba8d9927b232f2380c163095a129465e835f1b1d19ce12e8d371afe358c202838518b1123e04d825d1a6e155c2a9939f083a10ec1ff8d8f1122234c28994951979101612e8d370136058c2ab85530aaa123c2cb85af1b321b6414484e7117622fc89888ed080a15b42f4448f8aaa525465e817509d222ec89897452e8109760b185a7007a09746c084a9091e358c38086731a991c060b184a90aaa54cc4398879225e22fc16c84e9255e3162339c55708962f5212ec1630b4e19cc6a6825d1aea04646b1848f095e1aee2ac8d8e8233130422583eb0232158c4e0425d82c61274ba5911f0ab221e412e8d8e8ce7058c2ab85530aaa15646c7825d085a12bc4398879225e234c16c83dd0a76316402681df01e64f8465e464b88625d22318cd3f087235122f9c44b2eda515c21b97c48b870fa41184593964e33ac90584c30a0e1e222bec5eb198d15d6a538c528a9f12a4bb145138aa6109cb9f44d78db2139a247c4232e82458ca49446ba30633d21fbc4c107250fa68bb93ce86e7198ca2b436f9036235a1b6c4f10f4227da1aac4af096a32d20b1c1631b410c7e1ee804d22cd08c62d193c082c7058c1188d3b192610bc18f8d5111c20b6218fcc93046234ec0b185a523663ac413d82891ace33644568d9c85b3155c2aa9732858710841fe4231992608c46ce85af058657746b342c382c6155c20088950cbe17ac40d85f319b108c60b18557099a2044897913127c610046a88d7f1acd058e62e80f318ba324c01d85a50ed6155c10281ff0eca058c20e82311b3a4e9c69d82c3086e) (q (ReplayFast.packedGroup 6 0x155c65a8cbd195600dc1aa85350b4a4462020d777010d00de2ab845b1581005e001811d006e005c04386870ed6155c2a9820503fe1d945ec8bd50a86150456092ab17bd005e0438017292e112c6928d3700761dac2ab820503fe1d942d2872507fa44641aa88950faa206c9e392f904a100de0438003002e525c01b8d330b5a4f9a01bc003010e005ca4b8d2f1a6e10c42ab8555006e349421e8875178e2f2c14483e7296230f201bc55708960344584827d198d005e0438017292e348a00bc017006e0974444881b008234da12ec5570aaa0b641ee8c3d009a52c2020c0870b5a005c0208c3d2206342c2d2953f04f2197c2be4041802e021c32f85a52a7e0a1413d8d0b198e172c8c64037802e34cc9e78889103634dc01b84cd187900de69993cf1112206c2cc803b04da54fc6638287285a342a00bd497010d000e043804118c2000ca4b8c72800700dc63b8003190e101400b84a3190e000e0208c610006492a01bc003002e010463080370946492c6434037806e44bc43989fa806f000c0208c6103e20b6463292231855000e00b8003190e128c0b6855504ba4eca001c0170aa6155401b8c8b0b3a0c7c45d88bf2262229443c82c318fe12441e3800308f10b0e0208c61010e19e4a2b8c7b0586323a18fc087008231840b680170aaa13a427684910daa31fc9d085410d5500de01b8c770b924f6c043403782da010463085570aaa00dc6158045083e22ec897831e883f0104630816d006e30ac0ce8c6f002e0f5c043801f09ba155427484ed09221b7c63f8c8b25e619e42d6932d28ae265201bc017010e155401b82d9111222143e688bf1ac213a42488c7f050a0a2463789b91915005e6418c8f002e10ac20f43738ce2041c71e4163833e492a00bcc83002e058c61540179906021c0208017277a322c64786872a7202244398c65225e44c416c82c318ee034463d41638082529c6304017810e0104630801702c61d6c643849718fe19e40888c95241a54b463b8c8b185621449e741638aaa300c2799486802f1cec00b855300860f040b188790a72321a00bcc8f010e11fc00b85ad19160dcc63f84970eb6321a23fc0870aa6155433186790cf631fc6358497020e321c23f8437115231ec44782c2802f0ef40208c61010e129464586ff06fe005a252c37318fe125c20fc559190d0dce39d8c8f0b46010463080870aa64e8464a854518ee321c9e78885225e234c439853d1222076445c8c2a841716741e341338b3a5d34b9e4041810e04cc643820b06e6322c9de873b191e010463997772bba107463d85a50c361914be440418aa612c402085a308565b321b9c133190e0dcc63b841f18e612c41f1441f810e155c9d797771856107421a93e3191e31ec441888f07f90dce1058133190e021c1b9849b096231fc6398679098247ac96843738266321c043840506e631ca202c55706aa2f5420f844b18f5082e641840518e604cc64384a70ee2155c0ff820b0eca1294079835517aa28ec22f842b23562f92252cc830266321c253811d0aaa30ac0ba8be1316a2a2a202c133190e129c04383738b620f3420e83548267021c09993c918e504ce09984ab080904ce0998c7300820dcc64743e387d254f21b9c16308d631ec2ab855317aa2f8c282850d08be5e247994163886e058a12ec8bf10f227ea0b1cc7b08d6323a099d3c9010f155c2a98163010e0dcc12e8c610266321c21d970d261e322c61597531022206489788a511824f8c63b9129079a00442bb83ef08fa31fc2608c83095a0f8a099c08704ba3184647837302c6155c2aa84b3095e31ec21a8d7f2bba4c3c63b8c8b1856014cba982f30265097604384a518fe323c1b9816306be494c12e8c86894b021c25284d7185512962528373010e323c0b1930f06be10d464384af18f512961b98087191e058c2a984d718564c3c1af841d086a321c63d84a50e820ff464188911172234c0ec853c89af021c1b9939b1916012464781630aa6135c20e8435087631ec64383fd0e822254448881b11a6504429e8c6b03b2442a26bd25306e7021c1b98c72895f1094b9c437382c60dcc0438c87095e010c0b185a7010e323c643842b248e5d221b9c08702c631cc1b9930d18c111ae16191632b510dce0438373080b15646414373810e058c2aa84a906e630acaa08879117e13a40b6924a86e7021c0b184a9080a31fc64785a1220631bc36e82ef08d621cc43c913111ce0b0c34f837318f511ae0b184a913f510160218087191e058c24e974b127a447c177887918de47846419541220630aa1f1c55509ad097620e8aac843f154c5e64087843e021c12e836f885e0d562ab8bc908b62f52043c21f04ba058c1aa840506de10d421d8087023a153a043c16304ba087c1aa840506de10ec21a8d5b0c96235448988d311ee1d042358cab27360f8c6af8d57010e1a6a1b7c46b080a0d5410f825d02c6139c929836f196a192c46988f7285e32621b7c16304ba087c1aa840508d6139c1b782f30e010dbe10f825d06de058a2a7cd5b19560dbe325836f11b5139e2ab85550a46494c21c8cab27760f34987912911b6357c2bd8c43002a204440c91fb225e23049f186310982135c339446b880a0d5410f825d02c611ac6aa974b115e22a440d88d10c96356c21d925311b632aa235c405043e058c21a8d7f08d6) (ReplayFast.packedGroup 6 0xc65a82d907fa35141f18d8b03e244bc43989331b1d0ff62b081ff010e112c032845124ae5abc6288af12ece1cac35342d985b2314a1fbc6ff1cfd0b660eb8cb5002e16ac16c83fd1a2a0a14a7642d983ae32d410f81ff0006005c01e8811103244bc452887b05b25cf41e48d451ada10741fb43fd899a632c6c5421f802e087c1fe84b1093e35e46b683ff1a8a101c6c584af07d1101e00b83fd0962087c6bc849f1ada514404341f1810e07c4a948cd087fb087c0eb8017000632d4658842d092e32b41ff8ca707d20ff465c4405a25e07c4a948c9687ff04640ff43e9802e1674001803d07d20f121fec08703ae087c658831f938a4ef210fc1d707fa005a0ffc1d7002e0c7c10f81ff07fb12ac2518cb483ff000c18f840503fe5d04898887320e2005a0ffc21f09ba0c7c20281d7002e000c2a98d5b195607fc0ef82c38a76234c43c8870843f0c7c20281d70006005c2a9821f1ab632ac0ef84b10a76234c43c89331ac5087e18f840503ae000c00b803d2e82224446983fd043e11ac161421f80060c7c2029741226221cc10f831f080a005c1de80870aa612c424f8d6d07fe362c9de840707025ba421e84f315322b421ffc31f080a0ffa203c6790ac216b49de86ff2b461cacc158b2d09865d3a1fec1d7002e000c6bc8cb10962144a18fc559063e355c2ac83fc87ff005c2ce8ce687fb000c00b84232e8244c4439803d0462360218fc31f0a8214fc291801700060ff42119741226221cca5583ff0956087a1ffc003002e108c01e80870d0e1dc43b5855708d62ffc60587c308be301a1fec31f0a8214fc2ac80170006155c0ff8d63085e2ffc22f8f32863f005c001831f091e0ff42a98c0487fb155c2a983fe863f156400180170aa60c7c1fe81ff08462f320ffc1d7002e07fc65543fd8aae154c22d854b15a90c7e04385570aa607643ad855108b62f6210fc1d7002e000c6558cbd0b463ac2104c1d7000632f40ef8d8e840b181c5a441ff8956355a0ebc003010e155c2a98555063e000411d800d03fe075c9d08c1914962b5448084f3016230049c786aa83af021c18f823b040a19e48fe84f303ae4ec43554205810e082418f81ff023a087c2a08205080d087e006946d0a320ff43be84f323c907fe10f845b063e0034104808709ae139c2ac84f325e651b40ff44e7801a08ec04393b103fe081635581d78d8a075a0ffc11d010e1a1c3b5820503fe1d942aa8c03159e4aac60744d78412005c2478002843f116c10480170006087c247c423085e358a202c0170006108c2168d5a863f155c2a9831f08b6101418f8209002e0ef421e431f8412005c001831f084610b49258d5a863f154c5e6831f0a86024218fc553179a15545e58209010e02449498547046a1dd42b284f10d55082610484af063e116c0438555091e0e0411a97d10d5615942788bca891f0824257831f0896116c048855527062f2a1fec0870d0e1dac2ab820503fe1d942aa8c1515a64aac60d431f8412021c2ab855506e60c7c1fe809127062f5a1fec08704125f442ab855507024dac35584f117ad0dce8bf800d10390c7ebe8831f0d564b6cb57936b01210c7e1c0809125b63f6a104c08728b2123c226844b0412021c2ad8af10ab20dcc6a1831f07fa35f21b9c003002e10bc2ad8437010e2f24248821f1a82142c2a0831f1a9635c2104c087091e11342ac945904123d741b9448f810e516424784070ab25e3c8e5448f886e11fe6f9890f0aba156c20fc9c118a10dce0018017007a35d46808d811b320dcc24892070415101e2ab855517ad082604388250412021ca2c85570aaa101c5eb8559229d101e04394590aa61554227844b26b22fac286855d0a864fac0484209810e2094a4485530aaa1294008801304124dec247841f17d5082604388250cf6043c3b7855703fe08243b291fd274211fc3688511083a101c1aa8b592fa2309c62889ed2c022a248098bdc895f005c001842f085a363a252d48906ea442a247c0870aae154c2aa841b18324c1c278914e83df07bc111447f88fe004c0528993221511fe33d810f104a47f4368816908fe11342258c270ac2136223fc4172fa231f220fc44b26b10ff621b89c9260a085468b43e78df22724bf68a5513390c7e0018017007a170a161ccbd1b1e123c6b1425d89365cf2020c543039600de11a81f6802f005c0208ca500060b0c18f8d2f03be00dc12e8abe863f0b0c00b8041194a000c2ab85530ab234ac1f3831f06aa0ff422d84058a7e2f621fecca5157e04a45ab43e7800211845ea8ac1024a2a2218fc55307ce02c4563831f15850f9e2a98a3f063e28ea161c017008232941f382c2863f12546948505063d0f9e2ab85530ab2150c0068d2b17b22a3c23081752ef50c7e3928d368587010469780170006155c2a9823503ee072c5ec845b179a09762188d368083005c12e8523008208d40fb81cb010e16c42ab855317b2116c1e6425d802e021c9e4825c84db3564bc78ccc84bb01040ec8003196a00e4136825d0586356c2148d8e8587021c2d8939f18a635fc6a282d91112206c26695dd1b15097613680870b624e7c629825d1ab635fc6a282d911121f548da8ce884db107421a8d5b04bb5d048a493c68083000c020841d086a10ec12e803703be363c6ad9741112a206c1aa812924b1097621d8435083a)))) (q (q (ReplayFast.packedGroup 6 0xaf414d95351de10fae2ac811987d604646e0869b08f504661f58119013d0fae78a8e5502323c2c2168f1707d6626c6e043eb8d3e3c3478a8e5502323c2c21686dd01a20fac8888f13094617e236ecf1901e63c5c36e869f1e1a3c5472a81191e1610b4787843d10ea119c88885cf011e5da4712970505ad0fae1f580d1222217e236ec69f1e1a3c5472a81191e1610b401d86450cbe1b7478c43eb81a20faa36ed38512a6444430280d11e1d1aee353948e8d3f395408c8f151e1610b436e8dc101e63c6434f808b2a765a7c43986a722561aec78b85b91de24d1446e835d058e032477b46bb8b5a1aea36ecf0b0dba4e1234fd1b31ca9046672a8f151e32046443a8f0f1afe3c3434f84350e491a7e322865f1e2e1a7c91c8dc08e4b3c6472a8f15023221d47878d7f1e1a2e4c408912f27763c5c34f8dc100f64f8c06f89648233046432f872482333c5c34f81188e4b16bc2f593a72ff51c0672a8f0b23661b76144809f1e2d1aee32f85fb0bd63b7413d8dc10d374b6c92d46678c8a17aa2fad69f0086007c1de8a090b964a8c14d8ef104ae1a6c78785f50df2199a353c69b1de1175e88b8f1087d762b40328ebf089635dc78a83eb0bae125c788469f9e324c3c21d8f15086a3c3c07998b7222221d204fcf0b013e39547788f19085e1a7a04fc65f0b5a3c2c2ec8e551de23c6404f827b0bd63b7234fd69f0d37051c2d487bd0d3e41d4835869b08e63c3a34fc1471e16010c3de82bf078221f443b87d522f64d7c3a08b951ca91a6e34c90752a4a2bba348c42f0bf21a640b246818cd2010c8c746798816587411946738de205ac35186a512bd199e3768c7d011115f623898468aeb15d42be8a528cb71d3c3aa87888c974b0c8c446318162020230dc20f29ad17ceb6f90568b873dac13e8fd6827b315409e45a78f3a4af22bec125025229aa2b5c56b23fe384c2558e328aeb04940938aae8ad7370c6e584911b91121e24391a719aa00740b096990635155e03194b08aab08e40ae94f085a7166c14482d28aa71264a63454fa402558a076c001003e057c8cc91e5035e01948ae80ec8a8f32142c74545990a3c7a29ec46105760ac4b07453baf1e19e4adf45398d8e5b8a28ec5b91c41144e0b586aa89db19643c444e78efa1b1441044d7a75e1c4a0b3c1671bc1131e1d683af20b912be0b980fd20963edc6608b92893f412c82384311d11123e36e8ed68907205c2b8916e890300d4b3e4477807e11da23ec73f0f9e4f1a23cc4990936051a23bd30110321fac40888a505e61f9c23e852f22a511c617688b6881b265c28e8481081911ae11d93ea883f1bfc6c8897102023592203d19b10b24cdc15143e3a2fa4d7a121cf231e4e10c472b4141880e19ec3ad87570ea2090c0a086a5083e5c8c458896b06ee0b7c1f18015221210f4c4141418282107a1ffc43d1ab9050633d875b08e24d1c0a0816b060e101c3ab837706fa522416f962b07fe022c0d843ffac5e5afc013414188e211ac1ff83810cf6565c3ad848902820ddc33d82df00463a5421e8935173228dc5e58abf16ae2f34c1b8bc888e3101c8a783772305101e203846b88e20ddc06444078cf60ddc16f84070eb644dc1be83ff0702107c3ab8751048611ac2b18c91105e24d490284772e4605ac63886110da20c3c36780891bc2213223bc65908aa0aa444d446b8cf60ddc16f8015080e0074011875b226e0df41ff95970eae1d4412182e708d611dc15e84c708cd11de32c82b318e20fa4010447181ea03bc648446b883259942bc8680880f101c20fc377272d101e22d83ff0eb610f41bb83e38eb61d5c33d82df226e0f8a202d04720963a2443a903487ff19ec1bb82df002a4b421fec5ad14aa17da1f4d20123210f8e011841b2a3a15e424143dd803e22c209ac29b08e2257a027c4310269000e001804e8787000c39e436f800646b21aac0032bf50bfe001938c85b3000c40342c380062012106c00304190aae00187be84db000c3b9425d8006238a124c00311bd05ae3ab816a843f285412440b3905e02ca10dc2ab199d07fe910965a83af414c1758fd482672c5c6fb8f3d04363d3208cc2891b8102262d68af107a9021e176817301fa126c661401784724dfa003c08b15c5000e001801703ae02242ac8087000e32c424f973d223e21e44998d80800f021c10f81330006005c01e85570aa61554248811908f211dc003856b299e0f7208cc017043e04cc0438491000600f42ab8555114e447c41f88790e920f6a043c21f0266021c0ff80890aba08242ac81d7002e32b46b584ab07c604646b8421f83fe02240f8c55d086e156c2258df3121e107a099c08703fe02242ae82090ab2075c0018017007a329c6a181f11a8212ac0998d48841310dc282882f05fd07c600b81d7194e12ac04381198b5a154c5f180890ab207fc04385550a8214144e9826d17c10226001801703ae022465a842d043e0d52044c21f002e000c1b78089043e005c2a984af1b1e360410482c28113087c00180170aa607c421682d90112077c29d88cf11a6229443c825d126607fc6a681191ae9022626e81ff03ae005c0438687194e03441fe8c97197a30bc044985719710b660018017085a075c04383e905b232e465e8933080a21ca16cc003002e10b401e855303be14ec4698879078507c610f81d7002e) (q (ReplayFast.packedGroup 6 0x407c8b98c9d0c8e0ee2050d0350b3201441418d7f205602843238a5d20f223a431793f0814340d46bf902b1a1a5cb42b9857100620144141912f220e4f8c66580cf29725b040ab80a10fc502be018903500a20a0c03f8fb10f8a407c89791071afe52e481593e32d824b9404c889d116a02ba1e4c7ad050617640398240877316ec141847507920ee2120c24130710f2635a871b0d121e341249542815f0a0c029912f220e02bc6658ad7019d0ec621d843508090906b7882412792127cbcb84048483381c82690491d1209041d8903508525bc458343b19c0e41348248e8904a20c4424f8e0700625bc41e586071f6d0c468268241004e4ea421c8005207e16dc6824251a092381c6bf902b00a60ebc01880270e82411c9d484392de2001481f84af2aa909062cd843b086a411c81a904b0e8244f4b9488fa8173381c013865f2fde40ac02993bb2bba17ec93585f71d12107421d90350b8e00c4823904b0c0a4de404d83b1292e00140ef80b90f9e44c43d58403120e03dc27d8bc081a716948124089b1da25a4c66406b80d65c4c0b0816911de0904188808904a2034c035913f0bb24a74912810105365ffc2698b7314de289c5748b6f21d22d8a188c06b27ad090603593d701a62d6c0359713227e02241b681610112094489f926b25665ffa044c08900d64a7415992b2811301acb89806b03ca16b403580890df248c2044c3110b9609040448c7d01520944477925b00950946035929d056617042e5806b253a0acc13a830d02d20bdc477922301a644fc1e4939b036a518c93591fd04a24e6cc2643c9a27e01ac2e58275253a0acc18893790bf50946128969f10223f44693901c81a7172c0358275061a05840b487c1253a44fc10e8211054e034c3de924b1b36075c024983f079243c42518ab32ae6197439f40d38b96090437d80d2879301ac94e85cb0f8216ac02183bd227e1cf440c887b249629ec1e4473d8562094c2ec82b30e7a518239fd7c90e7e17e4878473fa3fa2acc382810083df07a40f7473d8e7a48d4158828d105620a43fb87df10d61cfc5038985055e28d239fc11d15161d2c11591ae8e7b207494e82b104a604742ec8b21153a293cbd1822b00f20a3441587f70fbe221a399c4f121d51c9611780c5137a4ad2380d1c114a91b763ca879118391aee179847100a91a9e087934c8d3f3a2c74384771d211a0669e8cb28ccf002c86f452b8f120da459f447988f2433c2598f46884b11e486884b31e910f3e1e789450a5e14b45e943cf979a14ac5fb409f8ab24eec9298425079e5ddc3338c9b21a2433404f930f1c71027e14485a91d823d240ef8d7f013e429a333c425079e326c864442589824b521e7d30f2eee326c9dd83cf087e0f342bb912900220fbc260868124a635fc2ac84250cce1a7c8528e291e6e51ac85184cd096653ca333c4250ccd1a7e214873317911a068678ec31c7613346bf8811297a42a2333cec31cb60bcc5ab44258cce10942188d7f1d5d199e75e84291afe428a332d7b106b517e61778fa08beb1f4c3f581df086242b22ebc14705a24d8227acca904e9126e997914f185a59644db90b72ccd11f606180eb24ba4b921f5c4f523f50f7e7c5827908f61b541ef8f6d1dbe21147c943df88f61b54238925b02da010c2d583df012e3b6c91f8f6e87bf16ac92d847102da0f7c0a391c91f390f7e23d86d50d010f0e42a9180850352dc1e18005050203ccc5b93a71dde3a2c743849b08ee4ebc02a43c3800a0a0407998b7275e015474788db102e239c74584b30e8237ac73a965909124c3c5bf87f8850303ccc5b93a700e600149d78055296e16a4987841d086a0a0441190512076077c8fa4281800a0bcc01c88db10321f4c14094d9278e12cc81b4281800a236c40a917b102244c417985a90072077c0ee8fa31a223e044ac90370b76181455c8df90802455c0b28665231219241e187d6849f16948fa412bac6e170a08cc03903be11f202ac1191c1e01540029053274e03ccc5b85f3007e416474896e71f7e077c66b4119800a00cc02a90530232415c2d78e9103be577481e8427278e1f5447d90590b4a21d48ab86672d51046602a9053000a167c144812b20620464266956100f640f4408864501be10d48978280825735fc81e81199d22077c04fc42723e9015621d8055261e383a02ad70d20ae10ec02a904d22524efc64d80150af6133482291fb102212dc260912f199640c202ac43b2e1a01cc82c800509ba05d40d88713150e2a4c8dd904508723aec2148e90800b3c6402a8e551e2e166408c80051e1610ec987803b1b8213344088819102a44c43e9917b1c463c3c21c8c9b1e21015608c80052e1a3c2a002cf191caa0ef4380812b007a027c78b81191b823c3c75f8f0d046221f43ea8873225e44ac2dc842f0b46327c12783eb07be001402a8059294602d411380eb0fae0aac0dd93451de10fae778883b2a6904ae6e080f30232148c0958f0d011e0fac200843f26ee4a3a1f5c03d226221cc118412b813610bc01e85a30462528c439887d22621f54b9784011e7606f42219214813f197c0958dc1077a027a095c12b0bf6496c21783bd2efa501427a85ad1e264edc35d412b87d63c4c2fd925b130e3c34079808b085e0ef408c93932d3e21cc895912f0bf21e8c35385f507fa3b7409585d68bf3) (ReplayFast.packedGroup 6 0x4e12446c65f0fed221e05d8713162522162d296969107494cbbb82b100024eec1e69129261e15dc2bc857b0022004c00a84612322105c6f0888309f22dfc16e82e515c9220e8948015079a15ec64d977706da1abc8fd8871905615641df4855850e0a146da40298b3e00a22b7c56f1da52146087934d001a0512426c72108d9212e29b89be899727b426547bdaa6a4454a17413b8606102c09d42e58f7a0bbc1724845a7221dc43b941818e3e060213bc227016209da41dc3410bc226641ce876d2ef120ae4158381162a14c4585482b954214cc5854829aeee3d02235d1d723de11aa411d2952b224a32410ce6704fa39ea403c49b0ac91fd63fa8806903b299cc37480988a6119a319c6830c65201e6d9958f1c8d1f162dd87c4900b1b7c58947f9a866619a3fbc0d90bf51fc699c92a48b6f16dc18c4105820a438205dd35b0176009a3d6c33f0f591fbe2fc957289331cd4308424f8852093a165c491059511de24c847685cf0b9c92d47e78b3642ca10bc2171d2d1b0e3618dbe8dbb1e5c36e4481808612022f1c2250bc519b6116866c8cab1954b6c47e5856e56023f1ce371cc91f8690d97e28f8b01444bc47c3832225d23e0c19d26e51efe51998608f5f0ebc9fb44ff843213fa384c2190e111eb611697a68f4f17e4c1f479b9d8e208a0c0c4e1030112ee07984ba8f0f1e6491946a184fa1a82180cc7d06011dce0ae8dac8a2b1454500467d85a2508211bc21d046d133e33e84ce8edf17cc3b784b51d991dc6a2e830f0a5517ce2f982872d691dbe002828704f23ba2172c147012e0b943de44978ede3d5479284971e8d1dbe83984b124e91dae108821d19651d961d087618bf23bf230ecb11079228645508b071da2187456d4755829e02da3a7d79f2d6d1d2eb8d8ae48e934a5497f86528e7f0afc39b440f957e0244207417582ea001239ecb07261e4eec6f09129079a00442bb86fb85664642365d02d0db240c2207c40f00091abe3579129002a4eecbbb87a10e1e1b1c4d2930f24a6027c36a945d11662d5a357d3bb0d4f5ddc389469b86b60d4c11d98d489cf139c386447f889611fa13bc61904ed18d601384ab000918ce70a8da71c3916de53a86cb293915ce29a93868a33146c28c821726790fa63a887571872344c1f445478f4254621f3c4f126e90f7e3be95d919ba0c5a06cc7a101b107fec088026822b41f46e28f27095a422a06cd4150cbe49acbc980f3011e022c9d3801f0daa4b6c11d83e7022a0c740ce83b101b256040ff857305ba16dc079808f02da4e9c2ec8467083a116c3199586822b03cc00f865f24d65e4c04792db07ce08eca0a915d01165284b1a871113ee5c8c3598fe1022a08644a38ff4822b03cc045865f24d60b74047823b022a007cbc992db07ce05b49d385d90daa24742a3803f07be119c20e85490a7e18cc5b58b73168a2dc489a8b748c6729c42e0d47d19e50f7e079808f25b608ec48e861b011649ac16e9221003e5e4c1f396350a4600348ae93a70bb2116c22c84192f1217043de98ef07be0f222e0c585144e2dcc5588b670c9a26fc48445b7b00e5dca2bac0f3011601148b38d93028915cebcd858f0266261c98a848b034630b20ccc18d0332088a2b8c5770b061b0c4b0403f8ae200fc27b925b21cd15c67c890e7274e036426e8f9109ae439a01fc03f2c95036687380f301b215c47c890e708ce10ec34d40d98ae63e4487393a7005e15d400f808b01b20e142db8c3b08b116de9d789408aeb03cc8734573931e439a2b8d0e71f22131e231930e895f18dc31986352e6258820ebc5f903ad127e6e0847585d20c446f8440586e20df455b44038f2224c490443c9b1b62c1a1dcc1bb26650ec61a6925a81db057c07684d8862319ec0a086ae85c305d425682d2859753d490389fa84a308e42aa8ff5022d08c60d086a6819f19343f0985e8173024400280af8aea5ef2018c09115060012013ce89007600c470380271f6e03cc00f80b92092197c92d93a7011602bc2f585f724d65e4cc2c9405203e10747bf85b52056131c2d5805b2096033c408887311e649641e0885d0d321cec4e4904c819f181c04c912b101a1eac9a282cb06ba0b847e940b98062381c0798fb70bb2033c74480311c0e009c8258231083a02e2118c607007600c47038c1f2a36018c7848953203d033e2cf85d91d123edc04c803b0062381c32280af083a412c32380cf2a3609f42ee80631e12407cc0983ad0462528c439887d225650343ea93452a6a0b1c3919161124a4c7c1b140cf883a0ec4c1c40af815e407c06784670b5610fc8a683c510e644bc8988251206a501c7db42518062381c013843f089640aca4d8f7f0bd6018c824976904831e846a940cf8062381c01380b981724e7c80f40b9877a45ca057c0311c0e009c9cf40a18116462a03fc43f2b3900c6018904900e602e4039807f1bba00c482480270b7901fe8b998388063412c0188f7f0bb201ccb7884cd103221ec05080af203e4b64a6a807e815f412c2ec80731d12127c21493c9206a413412883108143176403996f10482412a03fd02b01a240d2018c0310792412a018d04b1d1200c407080e3014100c60188051050602bc03f80cf0f890286050972d019f40d42dd8283225e441ca5c91b3203e35fc81583af27c65034b6040a180620a0c68685710142))) (q (ReplayFast.packedGroup 6 0xb0c18a40bb804e564c05d86db026d11fec26802688ef10bc6b444579cd23e142178f7882e7197cbc9413185da0b8c7834087a776431a01ac59f010e00d42388dfd0db6206440b88130fd6239c3d885530fce3cb475284b3026100d6291859f051200d400284b326020bcc23b845710222064409902907e644bc3e587b10fa21ed2043c055028e167c1448471010e05cc698909688af001434f8477084e40ca221c85530291106bdf97a314c60cd4581442b832e01140ce819f003e365c2278c6288431e2422b851e883f2e341a981fe881333cc1688a7087fb25dc64243b588f6197c1da43f799462f221dac6f90b5a17dc1fe875127d90dbe3d292bc837326fc4e74171a73a510ca1f415384564bf2044c089000904661178229142103d60dc8de681a7034c9dd811902a605c437c86ed01ea2f220b8c0d3277616b473f415381a638349dd8dff0856108470481531c05046606993bb02e103d66ff8027094618d42488e091c0a4e842838a5107f9034e08c8e0d01a636a420e80f48233034c6d48119087905c62d683f681a710ec21a8e091c060c7c01394972776001420e8da91c1a129c01c81df01364f1c06987cf1c0a44c4b97925509f600547d64119abba04620a9d5dd1bfe16b421b847f1c02383432f85eb1bae36a42179393139621cc20f912f004e21fc88b84b72efe381208cc65f1c1a37fc9c98873225e16b42f58dd71cfe511c2fb86ff142a17240138e01222e21fc70284b70a22401a07ac4371c06197c2d685eb1bae37fc9c988732262026cb9784010c0a21dc8bd887d0faa44bc2d1803d075a30dc73f94470bee28542da85c90e32203470094a31e761024a2484430882016c43f81bd044e1e3c3d581530d7a0dba069c0fd0231013e2d580d2806300c4027837d02e20d6c2f882bd0a7a00c41be817106b6013c1c0913306ee17c415e85cb2b8e1cac07a8cec82e3013c1be81708287467c1da81110265013e01884bd05620acc153958b19f61cac01885fb069a1e641858c5f21ee12ec18e837d0b5e15ec2e583810bb217bc0278935150e2d5c5839711157e2f3c5d68a370f5a5e2c0ef8dfa809f15ec2bc94690832600c00980230286013c5d845ef887a116ca8e9667107a004c01194c50f6e050c91a44bd80620df41a883530e161bd41538c5f0b4d00c632f803087f30b945ad4031870216bc1be84bd0bf60fe415880310af2172c15385ee80630db47a0917125b6401c018809120ea013a25ec37d0af2172c32f847b07f20ac415384bd0bdf1e643a985490aba5c8c4488466897b4b6c89243f98af61e6494e9133201a00741bb82de871b1b1c8994323803e17bc50a42c380d60c5a027d1710e320e041bb92db0e7662bc5f2825524fa219442c9235011e024436a804f1b9a051c6e882bd0536368c3de8dbc809f0b0c7278e491bde36e40ef804e85870fe41798ab106c62d3212ac37b15860954545838d04aa02441be83a1000a0b0c5ba97a316490b1626e950085870e8412a8091000a0b0c55897a3154d0b0e5ad825515160e8404880052f460c8c12a8a8b17ca287457a822506e20abc57d82c5166a0e240dd8b1f0c56030c0a782c305b220e442d8925097a4dba1c6c12316b5095612a837b1585095612a837d17d109565f282af166a18ac1b8878f0e760b5c84f838d145628745138a2f149a0954190932a871b4b6c29184f717ca0abc59a862b06e21e3c1a787a30bfa2f2429f845b071a1c4c38a86870d660d545ce438d97ca2cd4315838d0f1e1cec2ec926b2f265b4c88987390f1223fc359824905fe1c7c5d542c185820c8442943b7a5b6116c2a8426d844e616c1cc4053876e557c029826c8d13024452b80048c5b0d1458844bd84a60afc7b8426d8f220e1cb7d84bd1f8e1ae42cd94250b721a2447487b1225e20344ae88eb0c5a09b20b5c16b070522b667f8fde9153003488548a7933e003477a489f8702024498e85a6913b2aec566866f158d226eb568981084e3e5a448c5cf2b062dea0fec1fd2e45223e11d84f326fd201e9e691d718ad1d7e3d192e88d43141c528468b801a462a2ebd879100d0ede11683b7287d140e0de80b103c6513c3fd875f118a140a216c34116290986028945f04c10be69108d528143003400080a0834b1dcc9c8414382865e6a09bcecb085e41fa059c6df204d013617c8f09009a06d4845925b02da067c0d481a5028e4164238842d29da04dc40c90d110f6422c02181b5078a1a2c20e892d21061414059442d809a496c0d49059050e175a17cc42d00c63ea403290a1009a496c0b681a920b209e423886a120b211c413c8147036a422ca76813710224344883947105ee0be447a80968d434c3c21a842d028e3b5c35081df261e107485e809b27a91a86a5b90e2885b529c026c04d085a01148b380631f5209e48819058885b10b42ebc88d21c910b6216908b009a437413e82871f524164031925b22ce05b400a85d71d5a025a216c04d008e4e9c8b390e500c65f82026c42d274e221c76b803b085a4e9c872804724b60e148b38001033a428402680631432051c7d4888f160e02c455095610d420dec4e8488f885a496c0ce814721ba10ec87184a7161510b6446888f1dae422c02190e5112210b407990e31d7e42842dc889b01764b8244dc08f033a045477d4891a70a422a447d08b125a) (q (ReplayFast.packedGroup 6 0x8bc49281f7023e04a416a829083ef2b64c408aa90da20b22070c0e103ee06dc10643eb95422bf42b98b1487ab089c1178aba87533cd452243a7818603145994301895213ba168ca0d146229144118a3e85635b644a041ff88161d720c5c11325b5045e35d80048227062c25e84f70226084c158411389ee07fc0c5970d069a007c11d8113022e548a150c0b1155d062e27b82a12e1a07fc00f82d1031610ec3cf83a724a60c021d3d1290022139a180c01f03fe0a84168818b2e1a00fc5c0975d277e165ca5b879f087605b436a91291936004400a8c6915660c0457289811bb60a2413d8f9a86035444a8987b727f647da168c6f10dfa16c432d8af104424fb41ea42bd8b522212158c00104324a9c0238a80831707fcb8684f717020d341af82a1000208ec3d094b723be4a9c119818a85435c349e484f7128109ce75482e9104107fe27b81ff0e26525c2d883d3036107fe27b85af292a06c49d384d6820328c450c833f140501765148a43144628b402e8a4481e71254249814680df00b415e4017838e03cc92482cd051207fc037858f026609cc00b830b265e0a8415381e5090e142461483a7005a4e8a00bc2730b1e44ccb8982a7003a0a8455986f506ae005c20f406f859a0a240ff865f0baa558c58280c7059a0a240ff858f0266019c03787070202157c11185091ebd09ce38383a90d3501be139806f2872468406382cd0b1e04cc3c48d83111e1024158874a859b0fac70e8dc3095a38520e3c0f3131e22340ff9249038e4684582840907622d8c2f092f116c1071e079898f038e4922150c58f02662c9c3c48507267d07febba82d119ed071e0319439131e163c0998a09038e4e4490182a50b064cfc2848a0f24b5071e4c78133265e31242ad878881e7094c13d82a101e6071c0ff82cd111a5b22166c25304f6071c0ff827d059a223479242cd895a2234bba41ff9c2a5ac4c3241c784fa09ec4c798cb1c3103ce150825320ea07fc835876f038e03ccb7a86570cba022c18042a184fa09ec12982a105a20ff4bba898f059a62321fed8cb0cbe1fdc1f5c2d12afd0c0655987c909861a82150c1c70ede63dc23d802105761e7ca14808b262a195c55941c78ede071c14287f7054209e46ec84b51b750a8614281c984f237920e3c76f31ee0724935800503fe03cc0e3808f01160faa11ecb7f09123dc20e4c5fb0edd03ce00280f3038f5bd425a97f882f300f4a6141678de21bf4b328c7d196d053e11181ef26760c6a090c5830b96520207ac30131d503be9c989111b51037e36d8b12819738346ff80f51b51028e8578a86806b1b1429d402d805a0ac415b846108ca03cc00082bb006a2a1c5988bc7175a2f3c065822d160e0ff4b4394850bc217642ef976910d221b443295a10d5e1fcc450919b17964a4491582a12d26053c129812101464fe4b6d8da502fe076ca514035857600d42fd80df006a00b415b80f300025afcb21847f15360a240e440df81be11949dd8035005a0ac415b80f300025afc01381c902ce58ba06fc465005a220a01ac02d056e119400087a1006a037c9dd85ef0e1e1b1c8fc40df806a00b415b80f301be1fd42ac842481bf00d407787a1005a0ac411e82b708c2119415d84790ab203fc27881c70d8e099463c8c7d13fa105c91d80df036a0ed4b4d40df850a0aec06f808302f22c4457e83c915ee5ada23cc035005a0adc212c00123f2013e84c86c7076a4de201ac0ef0f4200b4158823d08c2119407982bb01be00d453d95af153615644878df3009e1b0c8c9882d2e46311422b40358f4200b411e846108ca03cc9dd85ef0e262694b4285590a2a494c64d9043208200d470241c9800260ba03dd2bb0bda48aa016d2fb047a01ec4f8802d0f420adc00081c883d34eec9e492ca8393126c1a8402d8576118415892fb0f4200b44bb823d03d103362c680878016566a016c23d00f60c7415b846108ca000415d802d09a62f245f28a8b17aa2ec41168985188221b45f488a127620fd45f1402d847a4bec03d89f10f420ac415b846108ca000415d80870026033489481c918ea0d443ad8681072a56dcb128c8d06ea00b2043c07b05620adc23084650576021c2ec807d2f264eec20b83fd01bb18ec06e967e87fb000415d8a8707fa2c1a043d2fb00f611842328001010e07246368425161a297cbe78b06884b03cc23282b705624bec03d823d13e2000415d924b123215ac7168289150e0ff65988bad179e18ac4a141c9847a27c4000924b0b1d021e03d82b708ca0004bbb97cc80f74bec3d086d50562118423280f30576037c26e855909e21c0c38581c924a6027c1e68c9b2252439c2bb85970af2004400980152322105c4fe83fd179214a43f1807b2d5a021c2a6909480f7109423c828900f621d484643fd913620ac1df41c9a5f613c43d082b1047a118415d83fd039107a60778c848393119423082b7056215640f486f70e061e840e48c79309e16ac020838283d313c426e87a1063a000415d811d012207a4992889f0bee577c5438bbd0be117de08889fc8be32eb43aa8bca87fb03bc1fe45ef88ca5dda2dac6190e9d16b6b1780268b571e747a0846108ca07ec3ae4553a7da1c3a252c049094914f645494828a3f0124a6944bd809222a2253c77513350eae00683aa862b5c04434891b129d0b0eb9091fa826f) (ReplayFast.packedGroup 6 0x2fec94a886d10962f3c22d853f0155072e5db80ad25b615045f9800d15922f945888b6106664c0a0aac339162102b60e580ad02aa02dcc0e868883972d840aa8ac9015a2edc0f18bcf000229045fc80b717ca04a419b8379000a4c0c5f68bf3259214fc0228d03270502b60568155801a2fe4548862d1522570405b802709f20e045fd8bf902aa0dec5db4155846a2f943478a91016e5c041169441062a219443387671716466c47e930902d22dfc298852704a62f3c5f981cb08b6088c5ed922b054a2ce205bcbe5016e05bc5648155176e0adc1be8371069e0d2c5208b61015e2fec5d196531715055605b816f15920c745f28229073221b40aa8a9100024b6c5208b610a464c0c4df8bf30a7e2f3a0aac0b717ca2d840aa89a309e22fb20aac31d016e05bc56482290732219c47e87a117ca007c5b0930313462fcc5f686c502aa2fec7a085410e564ec43528673041e0844210927882ab2b245f287910a6a05543a48699216a0bec01682030c0629044218569296505be5f2800d07020dec1ba8a9117f62edc5d18b610e42268c34c87e917da148c1f340b797f205bc5fd878d17ca2d8434a831d13be0784006837b06ea2a445db8ba3024e5704116866d13d21c844f580b70dce1d1443286b70d6a08042cc885911560d920f0c16f17f22f945b08695063a2b2409481e1176e0e0cb80930310d22fcc424873f05e905be5fc8be516c21a5418e8381159204a41be8377176e2e8cb149701260608a449c886d17e6148c29988a11e822f3c62d84650056116c520969b087a2f6c1f980c51292111422387c70eda05c20aacac902de02c40168a4082a308a49a58823085219ba056c1e1159102ae5648bf3037a02ac5488225119a200c32940ab959214bc38f81bd17b61cec4ef800105ae29045c58227018a4aa405580ad037e2edc411840312964b3c34b815502a21ecc80841bf800229041138371037e2e8a112cac917e659b4234871f17b62f9482d8bed044a1c7c0de86530ffa2004497937d17f213c4232914f19f229045c58149018a0e2c16c416f959208b43c8839f10da00b4520884b179e4ad422d80c517b5038608e816f01c10d8e091833900090c865bf83308007026421785a30006528a17cc8e508cd097e1f189168117409412f8fb2811341ac5718088800f022c80084c7000e156496d82b9303a29ea003c08b0ab2131c800819f09e6118c5e4800725b60ae45df4007857641ac003808884bb02245e4408b88c64c3c12e865f0576117c17c808f001a08ec32c808b0432186c156804519c5022e15c846304ba197c15d808f001a607417c823b0116457432c801f00e6251c7fa82ad1fda5a3c3a68b1515b628645508afd0f22030c058929885f30ae43d280631aa6607212ec463261e197c15982bb011e0dbc006915d08be0ae43d2807304ba0be41b18bd1064228da1b1d5af0e9a1054285976e86430f541678bad175e2cbcad783f308f90b3e3ca82cf1292030c59942f996262c2457e89b114310976231930f0576117c15c80730daa42649c882d52c86115c3a6908504ba3a0216aca37178e2eb45988a850c5e232a12ecb072c86115c021895683ef012442841e3ac52000452080b1256a03145ed8b1100022904b148bf904520d04a1f886d1002078c10181f683c700045208be50a66078a106c0b125f907de22d8631179d07865fc82b714820df45fd878d044e0dc45d18b6113762f920dfc2b925b61cec16b8001055e427c10681f7037e0782106ca291432288c190963883ef06ec390853503ee1fec4008859125e083434c83b923ce2e2a106cb6115ca2ca43c792d283ef46fc0f18b5f0a7e2d5a0dfc1bb06ba12dc29a81d90e7613ec93181bf1192233443182bf0fba200c32981f7044e4ac49178a6b023a0d3c90882390f460edc27b82b90362186c7fa8073143e1fdc17c80eb23123c0c15680c3165507de0fb82b7140507de39083890e7600049088a29076e0ae435f8a3914821e3c314825c83c31c7c0de81e1125e21b494a8bb30a6a2d7434c91e705722fb20f0c5351002194c5468001147a089c8df8b5c837f078438f81be83c32e8439081bf837e4df40fb967703b21cec0f08beb17420e249b8885f1002194c547800105ae0edc51f8b8917b2089c0ab85e483c306fc9be81f72cee14d41068b9f26e233bc42f8bb31002218c3298501151a000451e82b9044e2fb40f084a126a90836b3b81d90e76498c46688c710062184329937114fa000416b83b7145a2de45cd82270716055c06282d883ef2e945fa8bef26e24c64bc841bf925e249c431885906c62e8482d8b9e81db00343ca8aa101da1c640df872b0e5a59dc30a938702522b920dfcaa1162a4a54966937c81db03b4572800d154208bc11d8795066e1a541bc960b260651045868867161e1d9c27988fd276242d458a40ed801a2a84117823b0f2a1b541cb84dd25da1b44076831d287e2b944f688690d2a04a43c4884905ea1e74be882bf07d6051cb3389b7036e036c0cc411f863a1e541cd886912361a3c23687670dca137c9ce87190daa0e5c2f0835b001a08343478795073621a448d846d0ece4e742f0886711fa06fc2cc86e510ca466c436880110921c6c38e87690e32213436a827d0512249408f81f7108209b48c3420d8002290451e87a52b764a7a08fc6d505ee))))) (q (q (q (ReplayFast.packedGroup 6 0xe360168a22871300b451d4379805a28c21b2c02d14890d660168a18869700b45014337805a28a219ac02d146d0c560168a3885f700b451e42d9805a290a16bc02d14490b3e0168466859300b452440258d8e009215bd4071d0908ae1449056841b0bcc81342018bd600c61da803081df168c07741e78a9602e20e4cde1076a5aa40e48e0e83c72c445738aed14262a7c13b8ae082ab05541b641e1ab3e10c4b264131826255620e5cc7d0836116c65041c1822201143458aea80ff00b4a9d807f293505fe1c6916482a30eb48f19392823f1e7c6e391e9056614e2074d05905d63f6205bd17f0b0e4642047c333307501eea748053857200b40298463016e117c5d78afd146229fc03c80c5015a03ac3ed87d700f60c743ec87fd11321fcc5d687a50cb2023c5dd82b3165e0fd45da8abd172e30fc55d8c8d09ba4a5cc3c8bb2811f29fc1c080e880f700b40298a3108be2ebc06280ad15fa02dc53f807901d61f5c8cd808f0cbe3784129807a81d32aec5d880b10a66573205bc45f08c60ae45188bad175e0ae4056800d157602c497e87d90ffa2d3c5d8853303cd02ae0948bb080f748ac1598b2e80a702dc22f8463072e00b403d80ab051e014c18e80e9073221b43ef811f041a5c4208fd85f05f503a61cb802d051e27d44b98ac0816f118c1cb802d00f602ac1478053141a28dc05b835b14060c741cb86c714460e6443688010cb2199438b872b145a28fc2969340816f118c51b8a03141a1e9452292950a6e21b40a88801147e02dc3638a23268228b432c915e816f28345228a03016e290a055c07b00a60c74016834d0f4a118c0558a19141a28dc5218a23045203a45228537023e28ea074c0e9147628f434a81ca8157117c23187a500a60d3403d831d045e02ac07482250f2a0cda074c23b09e6126c2d340ab845e08ec22f84630f4a014c1a6807b063a00b41cc886d0fbe07843ca81c1015603a4291856509ba13ccb2f820081d301ec029831d045e0e64436802d08be118c1a687df03c21e540e080ab10ce23f4434891b04761e94aea84dd06de126c15981bf03c603a4080c0b1158502ae557884b16ad01ee006805300f6014c18e846308be0e04080817f0d8e02aa0bfc02d2e2205265e3966b17a502ae1c080ab152a29ac54586990a6221341ba8a7c815708bc1c0845f04561d8c3c88b1517be2d945f48079018a049c8c487db0fae1fcc44c817f030a02ac224814909ba2fc41eb955c8457117c11582b7005a1d2c4a48b58845700b411542b7805a0e040e0845f0a621a64426846d0e320dd41648af9074e210a080c38108c6014c18e802d146e29145118a3b0d3214c44268375145901ee1cb835a80a70e5c17b802d02021b54c0e82b7001a118c22f80531432280c51b8a39045a50fc32f82d710ca466c43487f3005a48ac16782532abe2dfc51e4053805a1e541c081c108be118c1cb86d5303a0b64b1d97110f2a0e5c36a981d045e50fc432919b10da2284434891b116a1fcc43786450cbe0acc18a8a5f16122b6c029807a862b58ec4218a89059e299216cc45f05660e9a15bc39702021b54c0e8795005a0adc18a845f000e4b2411242b782020e5c36a981d005a0a3ca1f886d0fbe118c22f865f056e156416c9711146e0bee8c48bc685b300b404782d91c1a38242188da885b321b43ef802d13ea083450c8a39059e0b5e1598a20859f21948cd886d114248ac972828307e60aee0059054841b0834544807916110ade22f846302020e5c36a981d005a0a3ca1f886d0fbe009c7a982b306b20b5c16780e901625c42080c2b7072e00b415d8a4308c60bec51b810106950aee16c800d000e0adc1cb845f07020aec892846306ca0cd41a58b0686cb118c543834b88c61e9432f804f0e1e1564bbb8a7a866b117cc0784630f4a191403c865f009e38046d4870f1c1615642dc97770fea37fc01e94ca85770e5cc0e82ba85b308bc1cb82d9066a6074231845f066f25b40f04335856e0cd432f879f0e1e00b4047846308be1564bbb833714f61fd484080ff13ea0a2c1f980b10e4a2c2219bc3972d0e103a16cc39705f60b6219ac79f2f190bee27b800708d50b660ae981d05f50ade1cb802d0d8e607415b815d062a0b6417dc4630476001c96f82fb17a10c560ae84630476001c96f8a3705f706cc2ac925314f50b6622f86c70f2a0adc368822485af280c2718a3c857700b45898a4317fa484cb358bdc856f0e5c363981d0da213e436386d10b5908ae5ea9235129107060e08a44844b08bc1cb981d073a21b43ef8463001a08945ea8ac3041a2f22112c22f072e60741ce886d0fbe078415d81e284032f5c5e5820d1589078e117839730aa080410681e317ad08065628379155d078e1bc8b5883c32b2c5e8820d17b9070658a839703c22a540e080791292117c5ef41e1962a07841998b6483c3118c5e9822f073a21b43ef845f001a2f7c1068acc83971ae426f9440837f2f4c5e88a3717962f2426f98ce81d30e9c074416fae020e641178a42816f581451d40ad84560f540068a7e80a7014c1d99366815713848ed400180022a4405b8b61015a2edc1bd80aa815b2d840008a91015a02dc19a816f0d1105561da95a0815705543444001800202ac1be8bfa815702b4000800d159206fc5f24001815a0034564800114824b6c5f28bb70396) (q (ReplayFast.packedGroup 6 0x2d5c5e88001001a2afc18e823b175a435c434886b123624140ad81330a46169c5e98569160d056e55f8bad21ae21a44248b5717a206ec0de8b99179a4ec45e9873f0521050e036802d031a08ec1a782cf028606dc2f5822282870034016834f25b6148c036811d02672eb455f8001066a1e5c9c34105a5b61e84099406d805a06340d087a506de01b40828133aaba132c67c4105805a01b42fa800d157e0e842f18bad063a03b65e58b85073221a4427825b26d101b603d802d805a15d41b9925300a604ca016c575259200340b6801b09ee494c2ac802d01da01b49d680ff072617ec8408caf020901b62ac925300da29ea02ec5590ac225bc07f921b29f60e4c227805c81db006c2ac9253005a29ec27b86ab00db0df4c0e402d805a2d5a02ec4ff044500b600d8bc9001a2afc27b85752592000419a8bd108f2089c3c98371173226ec1be8bd280370174006802d157e15d423582cf25922f2403692db076e006c0008bd3066a2d5c3c7822713760dc45cc406d97921aac6048b8517a62f2c5e88b570a6a137c19295f480bb00b411d8575036647bc964800d2762494c53693c300ba050c034c1350e2501763ce873b00ba04d46d7405d805e004c5e482cf2dfe18cc14283cb0bfe106403687110bf500b611d857523de0b3c964800d00ba1e842e4802d276204d453687132c6a004c1ee8458805b08ec2ba805d0f4211ac2cd92db0366056c0068551005a15c400082750e6e37841ac8b15154209dc57c402d80ba1e8401685890af60ed4280402d847615d48f7800d14da00bc02e92db0aa24b243d085c908d6166c08986d50366056c0b689c923fa58d4a508c690e6e00b4076800127ba01a2016c02d010a16146f140698fde17bc2778001118618643e68de300d103b65b28761159a02c41b2405da4a608ec2ba91ef08d64b24006805d0f3a4ec42d38a6d002601ac8e594ae80d7072caa8841880bb15d4235805d2a0203b202ec55b047615d48f78a0b08d6475c0d982cf259200340b681bf239606d4a578361089a5174035834106e21014058805c86831d945b18eb3091e3b22035ca9b25d6115c03596432aaa0a2480c8e83236640ba0dfcb8d2b5e0fcc22683832396517439b961b0a065ff44d4842f307d050e1be847882670084159826e81db2e3453d406588aa0b3a00dc01b01da156c11d93b123de06cc8eb845900da1dfc29092f30e220192076c23b2762156c006850d0a16113422793eb14b61efc4cd406597922eb40df833517a22e341a080ec8037143c11d93b100360fbc03285770f422f2492183cd0ab604ca032c01b07de160c2bb850f0f4208ec9d883d11792490c2ad8142803708ec008801b00ca0dcc201450f84764af42e88a970a1e13522e8c45f223a01ba2e4c8070b92174438a46318352001a316c4f3257918ae1eb932284bb29ec12e43cb879659fa30fd2cb13da285a30ac1350f0d073e09a87990b1e5e6c6b98cd5039e568a1eed79308310c8e03c82d6826b0ed41be875106461a8c352813507b9139e01583cc87bb0c8c1ee875b25b60e0484c91f901710f76273806e86471a8c35283dd0c56187c19187992f5e185461a86c3086a2f0a315c6a5079a185630f86a30d4a0f7419186152f5e30d408f80208c3f1a8c35283dd19b5185630a925a8c3b152416746158eb64b6a12ac2b904a9180e0ae87f0838b0a1c0e240f598fa03d22fbc8ad19b90f7e3ba83de815b08bc05640d380fa034a10bc211042d07ae00681ea809b01347274237842208da2fac4f7069a11ac06c90988b37043c98541c58b36071215ac4b1056917c63c28c4a87bf1dfc1ef45efb082468a2f6c6931255106e20d8f448913122491144838b4a496424192868bd7036c03744ed8cc213b22f2d69b2d8a5b1c7f4861f0bea23e22efc5f92dfd17561d2852a8b570e942cc45a9a0d647f48784599854e1dc22cbd16909e629ca15bc2b71ce109ae135806e8b2b3cfcb0495f68b2319dcb5541358dde04d4037458d816e16da2c3c6770e6a58322bfc4f70fee06c211ecb7f269e08f427c45739eb609f4775451d8a3a391205dcb1500f20d92059c0bb0db202ca2b4c33b0bc2262c3b695b48a5b26041f484428487403c296800f085e0ba4121452d9cf20ba472f450396ae2abc5af8b4f071a14b4281455f854e01ba0f1c00b21b100b601681e2837f00b40df416f805a05ba17cc02d05f10ea601683a885a300b4168405d805a017216ac02d05a904660168118803f007c4c4454d805a1d2a29dc01f0ebd14e601694c084ab00b412a4533803e207228ac02d1011142600f87f88a0f00b430e43bb803e0eea280c01f25d1139e00f8672881b007c20644e3805a20f226bc02d2de507b601681ec89a700b491a414d805a0532147c02d051d073600f81cc898f007c2ca40a7805a029a261c02d1ffd12f600f986e896b00b44b144a1803e1f0a24dc01f0fc1125600f94fe8927007cc054489803e1f02243c02d19c511fe00f988488fb007cc4e4479805a6152233c01f0e61119600f96a088c300b4b884447803e3f9a222c02d30651096016915c8843007c9ff441f803e318a054c01f0151106e00f95668807007c4e64019803e00621fec01f13210fd6016897e87d700b4b7243e7805a28121f1c02d2c3d0f5600f89468773007c2c843a7803e15fa1cdc02d144d) (ReplayFast.packedGroup 6 0x11466f90251d0240847d980b31e963b32059c6072a7e059440885350e8214bc89588a5204e3a6c1ae81c129124074a258fd08117024c74080930072022c53d90210076409466f8fb30c0e46d48f98b490fa61cec3a0829b1032409c5c98ecd27da4a82045c03b204a032c7d986070166107421b808b1692406c1ae829b049e122476640b383ea058c022803b2046034c55f8ebf203216e405992e11d9a018c91181971b2e10ac20f82a5090d02ce36a91cb0165034ead781eb157d032e2ac80050a4600ec8128cdf2046034c44a88fb0196107421b901b0c0a093c9ca81b7278e188413e871f0fa6206492c88db05d2479c4938fb30116101c5a440d3800a00ec3f688331036496410682e91fa23ecc9a2835d2306032455180f7286a05b409740cb800a00ec8128cdf20463ecc30380d3087e04e475f80cb2032222441f83af0b7220cc40d880f268a4964163835d041a3f4407c80c88273409480d95af080245248da40cb81a610fc8118ebf203216e406540d3800e0b3a065c02729360f6c7bc84b709723d2c80e80152f69031e0db901a812700e42ba8280807b0bcc00240399c1a00f46ff80cb0b6236a46f38607013200e414d9123237220c4449849f007a37fc2d892512752229c21a8e091c0a241c70140399bce032c01e8dff0072525c00240398196034c705803d1bfe36a401c8e03086a06fc8c28819102a1f4c8bd80932792382201cc0cb01a6382c09c86870392031c70085b904a636a40df9185007242c20dfc03d1bfe16c423a40398852181c01d918523722ae46fc92872b62206406187230c921f4c1518039249e20da065cda9007604e42d2803d1bfe383c06580050afa236c4088819102a44c43e9917b037e382c6f08de7237250bc14d8e09018e10ec70085b920be07520dfc0cb0afa383c6d4803b007a37fcb8695dd1c125fc49ef8e02819700f46ff80491c1e36a409c85a52736032c7058de1230a204429e8df11bce19a430391b90536031c9e28e00827336a42d2803d1bfe00ec5c9821b1022206440a91310fa645ec125910f027206fa049c607007a37fc21880930072383c928800484972e4c40c87d31bce00f46ff8049000a092c70484310071092e01e8dff172620548bd88190fa62044898821b00761694125860103ab0754702424b807a4f246ff421b807a37fc21d84351c1221d470141399c1e00f46ff94e724e63824bf880050afa10c409c41d5887206fe7118e02836f10a419541398966120a01cc1df007246d2065c53d0bdd00f601e8e0c816f116c032403d877a02dc70780d3153600f46f08138816f36a46f386071bfe168c54d86872992382405b8005019612a481c8027007a05dc0108dd7053601bc1d2837b06e2164c994917f1be217bc334946510223ad42288e00819702dc6f38dff1b52532404c893323b2032c23b8873037644aca9a80c3242902de54d95851bfd00f654d8da9007a02da0bbd535237220c4895887b11e60f0434c935e807b094c6ff803d0b460f14439887d22561f546f38129aa6a45844e180c30546089c86140b7953636a46ff8de7007a168c04c9181078605dcad888f303b204a489580052a6a0a64048917f05360d7405b826e8367057403281aa82ff05fc15c81b7043a162c18983190bf619fc157837b06fa0dc416f80f9036506de11f817f15be441415c82af06f60df41b881b71ee20324659926b0a8d06de92d85fb03673784283417f857208fc3d481b302fe0c340db81d52b2e0d9ca8685830cf62824153971f0a8e135c0df41d5847e0ae40bf830d061e1ea40d982230436019c152877f09ae14ac1be80f902f64d4c0dfcf1d017106de93585cb2b2e019c111417f85720abc0db817f0bf506de0d9823f055e06fc92d837d06f60ae400081b702620f2422181d5157e186456641d583aa0d8c54341d5816218641b241b7836e2d5c150838c837f05740d281aa836f110c57241b380ca06361bd809081e34624a3d955501e1056e1448f8e826738ac6d884291c81020e005856f0cce109c85c4065805a068411d800d00ca020c2d393b1105e06ca041c02d001a0e841c1808302661cdc41285f50d5504ce041800d0aa24b6c3554083801a00b41d0838300ca0fcc929806d034215d411d816d01064b6c26187f508f6112c2279081033207541b383cf0a0655547f940838ab6148c006802d07420e0c0d0818d00ca020c1f9806d063a08ec099860d0bee266c39b8df30a060b4422f80ad0002056c30c8acd03722eea0adc0ad1cfa02c444e40dd962a2a8490f8afc810708ec3ba860f02664af2032d253005a01b400689350ab60e8404180650efe1d4c2fb95b6810700348e5875b0aa217d41d5872f0e6d0196016925300da24d42ad81a10aea0194167807b0cb2197cbae80cd19d603745854065810600b40d0823b27621cec929806d125a24d42ad84fd0aea003422f815b00ca06ce0cc8a6d06ee3fda0adcdab19f617dc04380cd0db2220412589d68107494c036802d125a06d41d089350ab615d46d581a109fa00340b6838302b60b3c0d981b719f617dc04380cd07761cdc36c8083098a02c456541b7805a0b3c32094e1275906ce31c861082b701ec32c865f028712641dd4133a9fa2decbc3822280db00b40a1806d03420474000833517a204cc1a48b07170a20d41578b308267))) (q (ReplayFast.packedGroup 6 0x4bc145882b2eee167c014925321ce027c32284711116204c3d88163284a156484d4163a776027cbbb802924a6439c097828b0b3e20ac2388163000e1914214923921223cac84786db05e244a49df8b13211a00542bd879f0585058e0b185b90ab23a9a0b1c88b10261ec4920412f8052001c3228dab277656b4836859f105604bcbbb92530afa439c44588111032205489887d322f6058c0e28db9009a388c7184163800e00a46d5809f2776156428e412f800e00a46d593bb20da56b409981118dbe1a9c589400788be001a069c23b0355001e32f805302c604bc00380290566502c6f08110800f058c15c8029000e19643be80d3171a062c8fc40d385721e94b9180d32d7d04be0b18029025e00820b2c5d32541001e00382b90cc213b463c80f5121e14444aa40078cbe058c003812f0042378415c800d02225afc8fc97770a8d04be1598053025d058e0b183a102ca18dc87782ad0c1e084c10e84ed0eee065c0328029035a322403d4197af4a0d6a0b2c07b074205941a68197036606dc1c1873721a61e7c014823b0ab219643df41b7836604d47a041b38742065c0b2834d0f3e0c741f9841303f61054b6a971d18f216042bc85891912008c05294d1186a06643628383091a1254089858f17aa044459a8d7b170d065e006816587420d6c1a8879f0d8e31f420b932507420d6c3cf83510d8e31f420b802318f2058c32c972305b6457c295890f2a3e0e0a0b1c2b905665cdc46c812f06061cdc0b18c7d12521e7c1c1800d06b5058e1598217082e63ac052822304760acc20b8217025e0c0c05298eb04465cdc39b88d9057212bc893879f05b608d41c141398042047cc0e412f84e249bc137412989a61fd2088c3f306b20ae40568afd0566117c56d8b0925ca228c4378398805300a400340fb8c6a0162014c2b3025e496c4c7865f022204a402387a5257a117c1f18a0f1be6021c029939100a601140238e59131e13f432c831d0022496c0b680f90c8a0daca2e84ed18a204e4ab0827d1cd60ba407d8029038e1bc48e541399cb20cbc2558efb197e3dd49e8412f8566117c1d0807300a60b52094c65f0251023690d8377011904a689481290b66001c8b3805f24b6283c318845f0f4a4af46f986590476018c212812f1a8e14cca74412fad06573a094c00722ce017c92d86310f4a4af432c823b05721d6c6a395b68223003492d4109acce59c207ece5d1e723d4207bc52303c2567c213903a81a7118c065c23b0365031e73382e91ca102d69e480828167408c82a91b31d19025692d803881170a6c157948b052901fe740807f012a39c4742860b00863a342ce83bd075a3a3cad78257078a3d644a9829b10e6110c2ee864500de44ac898880d24b608e48ee82b70cc606941ae843f096901fe0218e8d0b3a0ef47778e69011652d42dd8a7b10222064409912f10f61ec405985e703e2191403f8e8281670ef4ad7808a812b010c1de80d11d063a3473880b31d1e181c04a864500a619844a9923914c200e4212810921fd02ce746841d1eb20a2402d4095877a3a3404a8a611eb2110c92d92db2ed1025600080431d1a16740688e830aba1564013809504123a1c8d284b909221784ba84095804e165474887133035016e22d805b0002107421a969b00b2010c1e2887d0faa21cc8958437012a4144745904f270a09f40948fb8812b10dc01c925b00b64b6c0b68059086a5a6c04a806322ce011400282b509621a747464095886e00e492d805b25b605b402c84352d36107404582b5000a529c013950109460faa045ceef1eb1016e003803880b300e4446803b812600e48128cdf2046022c740803b016600140ef81dd1f6602643038059012a54d414d80c71fa203ec17492591022206440a91310fa645ec065901b2b5e3cec2009157016a387c02d9322819740748108ebf0a0a40641d785b90f76203402d86691ef2409c9c897952dd1031e049902501163a0402c901d016600147d9860703be025474d835d2305025680e9021106244ac449881124b20ba47e8965908e613ec0634059812600e4812808b03b23a0405980051f6602640ef902103b6077401d8d07076603f4065841d086e406c0698253016a496410682e90eb63f4407b835d05323adcbd98831087e02548c487bb2e321f5c80c8059055503de33d95970706032400a943505ce094205ac0991022206489591310fa654d420080b50c5e192c49240d38766181c66f90231ef23b342dd953f02ca307c40886490c8e44ac82f880d1d3619ac1aa40cba4b6001407e8469204a337c0ec8e811f66181c0ef902102da4754813875b0ab22a8c8e980cb05d23b347e8953f04a220441c1912b071d032e740800503be40842ac802708d25fac80c846909ba12e4bf98bcb01620bea059c0930072337c812808b03b23a0402280cb01a6408453d8fb301663b3468194a700c651bc90b83f7004e408481192f3204e1c4c36c87410b4e304a069ce811f66034c80e81110d165daa069d0250c0e408c02280d319be0ecc07b8ecd2a7e2044406867122163f4207bc46902c6009c022902300c65fcc681901901ee409c12091ca81ef1a1c3898c0c81a716e468190188197024c01c90250116032c21b901b0c0a148c20e811d19be3a047d985571ef23b34a9f958d102244ac74d953503760a7490a40cb883a) (q (ReplayFast.packedGroup 6 0xf7c1038f412cb20df409c824f00560f3404191290aee00440099191039643ec04f97ea849f0c5c0a08f1f09a6110401c4207862e3d04b2c823b035604e67a0879d084a3ddc0e58f1f07fd04b63ce86b30f06486c36386cf0da2093c103823b257a0df4128841d0f3a49b434383810e7604e4c0e9023209e415402180671f762804096825e82731374112812f027203fc114808f000a5104a538b1304af0a2401c425186fa019406580f915c6607412e424f80565dda103c4f92a025afc2d641b983720f14aaa9018837321f443b881b22f606e442e84cd20a906e62668fba82e3515426a4157863a165a09fc75d30d63c7a05ac40901690406080838881770e0405d412794022462083c0650121041622d8bac81873a3c002807300b227ec43e881b10e644ac46d93d11f7a0134098809901860d741b882510525030e0a09397019250d40068555070500ee01d9809000a03ec92240c19f060bb477440bf9ba63c9205dca59081d020611792770731015e27b815f020a223a019c0bb152a030c5dd803300ae17d41278b8e80af030c5dd8033085a2ff2019c0c317760d94000803328f62f7c22d803301862eec1b28001134e21b43ef88691236041c3cb80bb152a0034566806517a64ddcc2f8bf100e606c45f484f70dd22ff2019c0c317760d9400089a710da1f7c434884f116a041c3cb80bb152a003456689e7024e01945e99377000a1e14058985f17e200cc96b808100e6081c05f80c10196015c5c741278bb2041c0618bbb01762a540068acd06ca00040938bfd0bea568422d8b8f17e22f7c0ab85f0820f02ec54a810717fa095c59d81b908f6000418e8365001a2b3411380c3177604fc485876d02e2168400086270c4a02ec54a800d159a279c1b28b650d1a632440588f31066022c31080b11ce506e60838bfd024f3fec000410781862eec1b28001063a269c436880101762a540068acd044e4b6c2918b6503722f4c29f812717d1015e9b486bf264e16ec14186a900ae041c25f42578186094614d806e824f27745fb40c387422d9458a836501762a540068acd044e2fa41578b3b01860dc45d381bb024e2ff42fa909f171e0b045f8412780021b5419d85e1236e11ec3559056817702ec5b28339162902ee58a80bb17760d940008b65024e1eb205dc3a101764abc01c4127824e2fa2127c3271629061e116839d10d21fcc0c3963a8497178416c4237855a01ba00dc1e3105616d2003c0070035089600383f08437001c30e4217800e157a10ac00704d50826003857e8403001c1004001800e00020fdc00705f107ae00382b08233001c08c41e3800e2c420f0c0070a29077e003850683bb001c1e441db800e1b720eac0071d65071600384e2837f001c26b41b7800e5fba0d9c0070729065e0039628830b001c2634163800e3a820a4c007097504e60038ad88267001c799412f800e1e0208fc00708890446003976881ff001cbe140f7800e49aa076c00707d5038e00386428107001c167406f800e01ba03dc437042901b69c9887722f621f43ea8873225610bc2d094c902f24d148da885d01c64c8202ac0070a71014e09a88468053622cc46400ba93255d2003c46300160e84005808300aa5ddc003805301da197c01480cc80a700a4159800d00160e8455f85e301da197c07f80f728c62eb402a868702da0c743228b57073201ec02988670cb230d409a8dd511fa1c642058bd30c0e11bc3c8846d216a01b42f240ff80160e845d6831d04a60cd4598919d0c5e117c5e340f78cbe03b4725825300160e845d6831d000e0acc19a8b31233a014c31785cf178d03b65838029000e197c043969b0c8a518c07686d527ea159a02ac0f70052002c1d0816d00aa137432f80070f4a4af4032888f04761a6c0d695cf022605643608087125a39646d5979b05a503de014800b074205b402a84dd0f4a01b495e823b0cb2439c953869b0226351c36a8b5708121702076c07b00150156005805500f5037e27985592252326c00a8ab3077d020e029835080ab015400580df0742020a06fc0290cbe001c27880ff22520f3464d8011002a15dc2bd91fb01be156437d98d081bf001c43840838052015432f800703c604cc14480831056037a041c00700aa197c00584fd01064f24be6408389ee4b6c08984fc80ab002c18e805507422eb4041834d001a019411d84f700522afc9bf85e301d9020e00583a1175a020c3ca8bd0810701540328029111e117c00583a1175a089419a405581062afc2308381150e002c18e8bc901ee0b2402a8bad0f2234e409382d681ef002c07b83a1175903de0418abf08c20e0422f800b063a052205ac32315cd020e54383e700aa11845d6800b063a2f240929267030901561d0800a805b044c8e5400b8052002c39e82b900aa15642b18083007211840168bc904ba06ac11b906a81075a1c27b80cb15e50156014800b05721cf401084610072197c09c4021805a06c2005c029000e002cad78039277600842ac92532792009c002805505c20aea010c0f703c24142005c0070016008432f80868043001c0058935005204bc14585590bb2008427e811f1009002e09780072776020c005828b022220ac05a93c901bf42ac762842921a902d65aa871301bd002e04193bb0052001c05a800b20da221a041d3bb000e058c2ac808282c7) (ReplayFast.packedGroup 6 0xc4988817300b615dcaf985c5225a3634249915f02c2455202dc0f7221a014c2d7854480631b1c9f6803103a64dec029826501921464ba184350095014e10e8067063100c64f18067047900ae96d83a1003f0cb41bd80b8803b15ac16680352dd1004ec038054802315647224009801200742a48030801300743ad805b0026014c002801f003a1524008970d005615643ce82670e22002472c837d2d45016e029801f002600742a480112e1a00ac2a0855d0f3a1df43c1821f04ce3354633836d105e396405d4053803e0074008970d005615043ce807d04ce014c3c1835719a9014e00e854100225c3400f807d04ce59642a4888d0ab20b34009802b00a602d4543401f803e0e8400f8011005600742a4801317920d6cb8686f500a7317c03d8e58803f004c015801d0ab200141be86cd065204d483240138056014a008c02b070202bc015801d0ab2016c2a4805d0022007cb1780131cb207c499792c6802700742a0854909ce326c89485790af6004c00a841909163cdc72d84291e91007e37580fd193610e47a1401180ba00742ac85410aba15243ce8135259607b400f80110dd6326c7a1401f9e8e38bc64d8f24802300742ac89f3026a4b2c10d801f2b9e0174015805b0a460e040088a8b04aa2d6c0808bb1029a2b0a008c01d0a9215743ce854103da04d436a8559039e03cc27391291cb63d242bc8011002610a4842943908323b8202ec05b063a007410d802b0ab215241c08abf17922a1c02e81352b9e007c96589f30d66073c64d87b91795017600e854900561564b3c81111e9d016e0158053000a00742ac806906fa00acb5f4053870202ba015c01d0a92016c44694b700561d6c3a985590a8215743ce821b00ba4ddc30f84db1706014c5e4848504cd017600e854900b62234a5b802b0eb615642a0855d0f3a0e0466a8267179201740d7806902ba55f41728b6315620e6c058859480bb00743ad805b296e15043ce802b19aa099c3a9821b0a9215642ae838100ba17d41a790ff00d501760c88bc904362234a5b8c5f0eb6014c5bd844f0822088c07c808c80b70074015855d0ab206b43a9879d03624a9c1d0854f046d00ae00e807b0ab21574015805b036212840d6405b8056007403d87830eb615642a4888d315a573c996805b00a62f2202dc01d0a921d6c2a0855d0f3a07b413340539cb213f44968cd3010d00ae00e94b70ab2044c0d8837d0d3500763ce801d00b600ac95e91270402014a015c05b003a1e7403892db00ba0224041802b0342263c037804b03f60a940d3896f06a609a4232408980ba1e74038862d25b6016c00e845b00de450c15281a706a60c2c07a4071803a016cc658563074201bc10b91272af20a948b892cb0e4e38941a88309088e088cab4802b0e12020a02dc01d0f3a016c09a94fb00e2159410982ad00a901c602d801d0742158c278870b00e200ac22d813522e216cc21e8171093501c6041806bb00e01ba02dc05b003a0d6c02ec3a10039016e00e83a10f3a4af400e805b0eba3d0402e8083005610f4a1e9455014a069a02ec79d0c5a016ca7d921b257a00740ca823b12de227c22d805d08f2027c22d8f410f3a0e0427f81a7089e149406f405d88b61e7409f805d1791016e3ce92bd003a06a4316823b113e016c22d977700e2012c0354071aeee0c7c22983930722032a035c45b0f3a4af40d4862d12de11e449a844f034e01c4210405b81061e7495e831f00560074b4d841d02821a1c26e819503520c741c0873b06a6271c7c4829b0d6610f44c183f3017a035c02d8e4b103e14b202dcb1303c61e4c372891f12422284437929116024a14552401d8f3a1cec00e80d302da4b6c31692bd020e0224035837d08b6029c3a88a97063e1a1c20e843d171a04b4039805a825b5a6c0e49463007206e405940a7803a034c044806b08b6041c3ce92bd0c5a08ec1c0875d1e8207fc21e943d28aa004c052813d027e0fe2044ca75254a050490d406b8112034c11d879d257a020c03281070c5a4b6c0968139089e029c0c9806b0a2e34847a04139926a2f246c4813e825b223404194fb08aa11344f180cb926a2f2408884968113034c0418065020e1e74316823b25b6032c0d58159025a04e4226808906fa2e32044c089127d04e63ce862d01964b6c6c4412d81a60194083879d0c5a1d7409f986b00ca032c96d825d06fa2c8a083c79d257a18b496d802b261e494cbbb809f225220a404180cb258253ec009806b08b1034e0698107025a4eec30a96bf02fe0cc2096d48701a61e74096813506da04fc12a8440825b034c00e83212e165afa083c3810122041c015879d025a04d4c0b84f1027d04b61be96bf01a5041e1be844101a70e0405c40318702041a00ec0310f3a0e0409681350ea2480461c90ff2b06004400e92d102720df422d917f028a034c539414581da02241c092c9017104e63ce8c3900224b4487f96e3240204d404185cf0c822bc43c486d309b60cc401c8a7b08c104b61be879d0eba1ca47a094fb243600c41c0812d08b6173c6a784190026008c1008145225255c45c6825c825b1e743ae87270e5a3d041c08083005604b409c862d171a16a4076413994e602e2096c79d0702605c91e856309e900c63ce812d042205a40ae856509f204d43c3923d29f600c40c2412d825a0c5c0a0879d0eba)))) (q (q (ReplayFast.packedGroup 6 0x261c5d94095800200440468bb103b20024019878f003a496c53f8125012a14fc0658bb517661c7c0de80ab0d0e4c6a055c4f1077a0b34965868301ee482a04ac0911b990236000808d175a0024019861906f21e3c00880ad2eca2ebc2ec8bb10a62025455d80b130be17f43ec87df165e225c47e89090866193c1f9876922861ab43a14095975a0024000808d00662ec4298861906f21e3c00880ad2eca2ebc2ec801d077a1e84006823524b60254484892f1d3e193c59787690c46036c3a18687093a4b2c50086330ab238d204ac379015a002401983bd0fbe218c073809501d502360008bad002200741de800906f200cc0568619011a193455d8909001a1f7c431925b1762039c0758531012b108c101928b176a150c3fa4011977204bc000800915fa004492d800d06f200cc0558abb020a023630c80ce802300043c9812f15fa004408e808d015602dc004803309ba29fc53481890d1e2ec2046c0110002023453f806501a62bf2046c47b025e023471f401195fa00440b6834506b600e2008c12f08f6373c04a80b9176212c4008409594fe04bc23d8e3f04760252069c45b01570de40568bb924322eba04ad37f2c4d00d60378217042a344c2c3816a803b007404a8213006a195414f8236806b000405c80ab006a007404a80d301aa10d42ae87a101ae1c345c086c12bb614a45d840d7803a025411a820f001216c418885911335035600e80b9012a08440048cf92bc206dc4ff92ca81a708d411d8009175a15740198a7f1576186429b89db1c81025600e80350f4202ac05c800913e25c3421d93c9010607a44a0806f01b6280464d8e331b9238ec71c84ad0265007601a80ab017200040048379006602b404a89f11762386c30c8bad08b614fc5d7862b003902566e1823b046a2a0a01ac035046a08ec04840358f4202ac05c89f106be385401a85f5009e29fc2eb8bb109c22eca01ac001015602e44f88b7d006a47e41a88038806b0024019878f06f202b41af800d00ca2aec22d853f17622ebc5da80950c524c8c70e802307ae00d45d940ab81722bf492d800d01a61e840c585f501b202aca5d91e921fe3b32055d25b01f217d40c587a101565174b1b8940815700ac92d800d00122bf467993ed24065b1c0558aba81a7496c11d80b915fa11ec09780d31e120e147bb805f143e08ec0b683d3275e3b3c2bd9627190a26cc86d90c1033a47547a740d3825e11ec92d823b0172002457e907b01a60674843962701aa01bc14d80d71d3a46e47b240d78d5602fa06ad151060600ac3558cf281a702e4097847b20f6496c57e8ecd0aae4ddcb1340b98172496c0cf898f09ee016423d812f01a6421c79282ed1d3a01bc14d91b91f85034e9d780c588e200aa05cc00115fa02e4062805d86f202b400480331762149c29a8bb51576116c0068baf14fe4624c0287d717722264278805d24e10316004803301722bf406285d9025e13dc2788bb114fe2ecc065806f1b66391cb4e829b0e0639246f486992371032e00480330a7e152c5da81811575031657e85591c2e3914c65829f1bbe00e205dc629222502e65d680b9001200cc2988bb081732eb400080090ab2391c30c8032816b18a4a8191972225029e84082890fe90296279823b02be13649c193130d9214fc24240958d3200aa046c4e51761022652f8b0902a60d62043c5f901d100f6238803d20b1021600480070d5501ee00484f70d5501d6172802a80e300ac4fc97f480bb0fcc02e40698a6e212c484892f24f5017602085430a1100fe4df8619125e16fa015cb5b00562d3c01f80092b66001c02d95d100021aac07f847b21ca438430c81d508765a7c844405b801200ca01fc02b06f62d3a017c0c50c521e5c117838710da219443587df114224148c4844926ba01d42dc86170c264c5c2f4871b11d2092489786bd07c100ae5728001005e0e34004822f005603fcb5e81d5121500ae1c68009007e01742a68c2300d202c4015805b156900ae11a8397007e017401583510a9a0e343d0879714d62d6c2eb818709c22d72034c02f16ad01760178009001a00cc5ab805b871a487c557403f805e0e3400483272eb600342fa80331686487c555402f805e5af419f8327168217d4535402f805e00fc22d8001071a1e5c4d3886916b2213c4a480730a9a0a0c02b85f516ba4da45a0403f88b60e5c0e2402f8012076c5b1838d045e00049d6883a8057153404a401f8a36229c21e400784aa0e8402d805d009e001c00f83a1047e1ea401f804f0daa0e5c0b681af03623fd4104861b02b201cc38a91e90e265a6c11984cf01f619d4a6d834705ba0352003c3a1047e1ea40aa802b00ba0634003853f2786116c004803302da07d4027805b0a460e5c1b882af0b36121cbfb802f008a01a434c81c903c62b7403883b50bbd01c60f1878f0e2a1acc1aa8af880d31b54034868703922b92034c1b52dfe02141a3405d8ab200aa02dc02b0ab200ac1d088572e1a1c4a011c38b0d7e57e200ac015004650d41d38007035d00c618897dc80574b6c0c6802b006208fc12a83a10f520554004817f08b6016c11093ed00ba15ec03482af01c501a6b9183710e7101769f682212c1a06cc20d82a715e1016e363931102e6016c2bb95f30e0229541b484928063540496d925b047e09541d087a902aa002401586c702fe) (q (ReplayFast.packedGroup 6 0xed4343806f0536496c0ce81a303520c74008800b02da01ac02f8ef301061594019841d0a4610dc23693cb0e3e446a02fc24704fa3dd4063922d000200cc9c985dd0c2621cc0a8912b0e3654d423682b51db101161d080f90056496c02285d904fa0a1c050800505e60ba4017805f02563e1a02fd25b005e03e402f94912405017e92d82af0349011607c84250056496c11c8061008a0f542ab8d0304324414b0e888d00fe09e402f407f823a01cc02c80691fae40b416581c1208501860158061000a0bcc174807f1fae0ed404b407f81f2223482b83710191018607c802b24b609e417182ed08e20ed41d28ee91e0a28242d5884480bf0b8c2fc83b51ee5002e015800b00e63ddc00e83bd07420164143827905de0b8c06085f3094a3dca005c047003a0ef492d80730022459c7bb806100be01bc156829b00fe01640d1818b00160d4a044cf6104fa3eba03fc31d066639b476391b900b901de146882700b501c68e2835280b70e64a3b8118805f0abc027401b8036001c0178009055e077c5508b1314be0e8403881e7058a01fa017c37b0037297c0f18011045a01dc36a835900b6006c93e886b120a2c1c22d897b005e2c2203bc359013e08d45898a5f0022078cb3a886b120a21b445087df10d21fcc4328343045a1e5c1c38009162a02342a5837515f2116c0448b090c5249c4a81918901760bfc04d807701c21b5c35c87af0296060a046c1e314be00440048b15045a07740468b06813f2a845898a5f0022016cb028b0a811b20ac3a7402f805e02ea03fc02b02460cf4034c02700260012033cee904f6373a02ed009050e09e47b3404f82ba013c0bd87731a1203e402e81650ba901761b88602809f004c8b6877306f61ffa00ec3b5003a11ec02786f50e0e01742d781eb00fd007623d804f0e0e007402e829f273616bc9d38055221a07ac1568a55254e46f41a8404f800200749cd805d274e06c4034808d00ce29fc3cb834b015a0e7c434884f00ea0afc23d8155009e2a3453b91f9264d02369cd93a70afa00aa034c47b2736017403487070b5e07ac37a802b14e201fea54852a80d30314013406782fa05d200ec05d0b5e0ed400e405d8b5e4434c65939b063e01d42c185c500ba0da4612847a80bb171c3b58120803b0e8423d81730a75004e2ac8067001a007400984f9099201740f081ee80bb00740098067001a13e426084c906e611442b080090d560174a95843d06ea116c1bd80d119ba040c0ab8967011a43c42694067803a0dcc04884f3314a019202ec01d013e52542bb837307d9009615e824c803f62ec0f7401d803a024400e925b005601740249253292a4e6c96881f7269a0e042bb810d0216152c11a837b0446019c01281d71bc210d400f85cc804b0d6c012835080bb00ac00e925b03b20174034807f31960004a3181b5063a04741bd8381224e06fc00880330daa0a6ca3b886910d6212448280ab05ea0afc05880b501665e2c0528dee816b518c0da8ed5014a3f3a059c7c705124e1483040b1a1021fd430c87c7214102ae36a800124b6518c34c80b1025202aa058cf990e823b4c75581f91b6d02ae05280ab0e82184c7e58de91f820a2434840ab9f8a37b4c4d8fcc814b02645a494a30ada181c3048e1b05124b8203fc06900ba0074052847b0de603dc1c081b503b200ac019807f06ea29eca4e87a703ae04dc3b094a32ffa02643a08fbe814b007492d838100d200ac019807f0072025434c84d280ff0dec892406980ba076400e8687076a0dfc1bd912524b600e4b4d811d14f601fc03498310512528c04c8fba80d35a6c05993850f8e406202ed24b003b067c0d0801d292a4e6c0fb818b00d215dc02e8de114ea02ac1be8f1a80bb08640c781a1001a575c02e83df0012266a00ec19b031e0684006801d0162172c052847a816313dc03d8009003a01740cf81a1275a607404a405d801a45fc157805d04dd0296033870522fe5c4c0f281fc803b0074052847b01ee320435840a58342063c052819f034237841b880ab89ba002427b92c907e902962db9330803b00040cf81a1001a00ac05280ab1bc22a841ac806f06fa00cc00e807b270a1e9a052c0a5015713dc23d40a580f606840cf8de1055e00ac3d39807023e46cc3b0409580723a4482c9027045646ca046c03914f22c8a034c00d03363472009c4f100261e84004837318620fbcc008552802738941b980132d5d01760ae8349055e0dc42c6404d809a0bcc6e8403f88e2045a011cf31306100763c7861900d1004600e800d002201cc000800906f200cc55d8bb100461e8427b818b00ba2eb401f85fd165d017696d800900661e3c0068abb06f202b429f8bb50e3e06f497c802a807f08ec5d680650106186444792a70c82049a011c00900662ec400e800d157614d41bc80011772008c5d6803f0055008e004803317622ee4347812f00021e3c1bc801d15fa116c5d780b524be0f5c48180a512362eccb1386b90dc100760088afd06f201e453f4011811a004400e800100122bf41bc8033015a1e3c0118abb001a152c875873306ea116c92d805d176636cc5cb8baf189e1c84314918926465d943eb83d90b46184c12486bd02a1008e0048033004614d45d8402380020044046800900661e3c1bc80ad1762025496d85f508b614fc5be8baf176a18a4991802307ae) (ReplayFast.packedGroup 6 0xbc1d0806f00625874849835303320aa43d085f6806300bc1d0806f0006043c31e8013060a00c4006837503de0d6ca4482a9142e5f2a018c003005e0e84008831d0056047415f809100b60d34434884905ea00249d6402f8006004c087800b005e0e941b882af06f65224a4e9331167e013c2c1857b02c6006c8ca91911bc100be0018011005e2094358933106ee004c015800b0bda1c4c04793ad012900be037800b0006004c01782a5061a07bc2358090805f01bc01783b508f658d4c28402f80163784235801a802b002c01c9463002a005c4be8de300da3d8a00ac00b0072006c77d816d25d63de2001c003074200bc005869b00060054017867b001600c4849954b047606b2018c003074201bc14d801500fa05040058303069a006c4c08e4b1baa0264a9a88310fa621ec9c9800b09025b1c0008033015e186412c4003802a002c01781b10cf6565c0a0868700060e8c00d8007055e07249218cfc800700541da800b005e06c401580110036110c0018022805f00540a09445005d000e0058002805f00bc00a831f0cf6565c01581410d0e002c01881c9007a0e8c1d28679061a0c3c1118053000e490a01ec00b08860044001c387066600e4002828920aa000c7dd4031802a00bc0158141270a3bec000803300fe186429882ed0ab23d5a017c015063e008c03d801a802f002cb7a91a93031005601e83a100b200ac00b85d9319601bc0088015008e0a6c1c3827b005e43dc2de402f805e051c7088e511dd605dc76c402f85e639bc7d480031ed1005e000803d07420164015831d057e00c4023802f0512005c13d806f002251dc434884f00be046c18191a1054a3a4c5c3932717c1017e0058029261a3ba2017c02f1df5011e00582cd00de0a6c0314031807a0164015800b00ba011c018828900c100c62d980591df64e142ac841d1e3e00c404196590d0a0f9420640478016011c726805f2709018e005804d317224cc439912b2a6a36f41798dee80c3019c179802880bf00a413e95851b75016601e805900c101761d0805e80b30e840158059051209ec03780bf02760172030c03d074200ac02c8061002a02fc3e2805d0236569a00ac3a1063a11ec00d8011069a003402d93890029018601e83a100560164c6580bf0f8a017402fc21729c63e94268405d9f260bcc76f40598016370c1798e1c807b002c015857d08e2001401e82f3041a3a4468d800523660a240018fbe8047002c01140478ab21fd2022c2f313a900be33e91b30229005600d82bf11ea24041338af5264e2c7a005c015008e496c01580730016525c0ce80930a7a17e2005c0151eee496c005802f0316078c589879306b20c7403983a100d600444a48b08805f0054015807301264ebc238402786fa0abc1b8804f1dd9005692d80a124b6002c0398015005e009a01dc35903c6003400480dc805f0d6418e83a1002200341368aa0804f00547c88027001600bc23d969b270a0934408910700760d6418e807307420044056816f10da1f7c8c48b09012e01aa01dc00b1626078c01580bf19e6176c1d0806f06a6538c14d82f704c633c47c6402f802a03e492d83b1005e1a1cb1b8135001a1f94008831d24b6016c43388fd00160e0c39b803325b6148c9048b0e805f005444680270056002c017938519e500be4a083b101f21e84a2e40159f22009c92d802b0016186c7fa888d2d36093440c887b005e1074004823b002a4fac01d963703ba04c201dc02b00e611c401d402f805e009c4468007008a018c1204045a4b6009c7fa888d1e0608da013d25b035200ac039804500f611c40134045a82a496c0d4802fa4b6002c039938500b26084017981c804f01fc02c401992b6398a005c88d01f2011402f800b24b601cc030808d0012003411d83830d1603ec30d8ff526ee00649f598d713e2097422d80ec803300ac02f8061000a0ba41798073011a03ec02c80f9008a01bc14d805d004e16643ac8018804f04c47d595571ce9006602f80f900c201cc02c808d01f600ac00282f305d2011402e806304a6009c021806f0022496c0b689230b3200643c5807700b6082c43480010066030c43c891b0c3222fc040405d9dde1e6c2f985c300ba5334064408d80c203e402f804524b6067c002802b05e60ba404685f30b8658dc0a08c810d5502360cf8005002201cc129800d00ee13dc112407f8ab22982030c04500220ccc015405f80be496c030805f008a496c00594e3011a01ac03f408d80be03e406483770d550206a3e84e90bc21ae4371407f833a0c740e380ec80c303e40d483b12c6e0b742c4857b01ee11f202fc02b008a01bc92d8191033a0c74005807300be01841da809b04e6260c05e808d002201bc044829b010201fa04dd25b034606a40ce805f200a00ac030809780c60fa435540899de6022413e845c811b15cc7ba89ac80ff54d441887d310f645849c9800f05d25b1a030d25b034606a40ce9005048e0114037829b00163e4418e8011038e33ccc7783c712a221cc303912b2a6a0a5c04e80730292065c000951101ca092a02fc02b048e0114037829b0016496c0ce8f9103520c74008816d00e60d4c36a805f038e33ccc778a7112a2181c00083c70f2e51dc439887910d244ac45f884f2a6a0a5414b84eb013a5864072833680bf01141a981350056537c02281350dfa))) (q (ReplayFast.packedGroup 6 0x1e003800900360014001801300f601d2004c00700360014000800b0041001e002800b088600040158057008e00649288023048e001c925827f150e0ce401c8fbb00f205e2003c005000200ac02b80650031001601580050026001c01f91270e0e556c002803f0121001e00283a100de0a6c01d8245048e000c003800d0012449c92583510de200b4048801f061200c2006c00500260e84be68009807e0012003c005074201bc0248007009e449a003c00500020e84037800303160d4c0068049002600241c1873700a200241c192bd0052009413481cc800b001400e807d001d001601d80010016001c0028011224e00bc1ba8033019a04d402081668067076401d83a106a2002c025806f053600d4152826906120ff40f98036805f001c893813507420004001800b07061cdc1e780512c8a090c14480a31b99004601d80070d0e0004005807b23be00bc09a800d0742004418e80030706266c39b871900660f3c236402f801600ec003807b254e0e84037800306a605744c182170616144a016c00b014d001601d8007074201bc14d8003001616c4002912706a204d437e86f1005a07640298e4b130200bcb16803480a716c42c88d12806b0914001800b1c9626041028088805b0e840378003070600d4aff91bd0b0d001600383a10006002c016800523be003401440058b620e8403781950316001201fc00100c9003e001804531de0e840a3806f05d60a6c007803e807700041d0801b00762c1a01ec02b0026006200bc03d00dd0056123800b002e07246ee82eb05de12a400a4031801637540188e4b07f62602027c0030316424c04893250d8e0ee400f403f80060114679895131de051c17581771ca5001e001800b27f500161a986ab0eae164468980708003002c01f94630056014c20e800300020014123805700320474009804f0daa001c1da85f90bde021c3b087a70fde03bc439887d10f221dc89587d5117e45ec01391b522c24d1442e822700f206ec390878f06024aac2774027800617e47df82eb1f55001e02b82470016518c0118443000e0f14008806f10e60ccc14d912b004d013e0158057048e002ca31847b0046110c02383c510e644ac042804e807b002c8eb82390079013e23d806f303a0a6c013c04f20a9001601f802b00a61074001800b00364e143d38005076a004c00691d7004e04d48f480071335009e005801b00a600ac01f841d270a001400991d7001a000c3d391cb004e00a201fc0530056015402b801b031600fa02bc00b050e095a02ac01d0032525c023403f8036009c00d816d16260004008806f303a51dc43687df00b6601c02a9497007d01560058039003a00ac0018075008e011400988a72aaa01a4bf586ca80a7014cc65847b21d6014c23d80010742004418e947710d624142ec8797000621b403e98cb005619443118a170c5201143ef88010012116c4d5805b062a2b0402a87ad00522a2202ac5230a7e4d245ec405380b20154001805300be015c02e909280bf014c02c83a100060d4c02ec45b0211015e88e800b00ad014e02c805d21d60c741d0805f00b201740048011000251dc435890510ce23f443687df00060e0c39b845b0f42016c0298061087a4af484994c52a390186019801100021e5c291843700c21a1c3a3920907522f64056928880c325040a14053863a0e84008800b00b2017c000947710da1f7c02a805d0012000c1c1873708b6016c3d0803310d6241443388fd0f2e00ac20e805300961a1c378806121260a3c031843d0152148c18d87470e32344a031c7a100660044000879700060fcc0e582d103a24a2438c8bd5216a2b02030d2db047610dc23f405f80b20e8402a800300ba00243d090eb070610ec95e89f121265f34107863f0b62119a02ec02b0742004418e835b032e05bc000800d10d221b4435891b0fbe2414004845b0066016c2b48acb05b208a49448bdc80b70004008801b06b22c240b680ad01e101661d08055083a004c029807b2af1014e015829b0006002c3db9511057a2544c778289099a279442e860700360034408873b2256022a028c0090aa1013ea9a8fba800b001400188f11fa1003e0078e528033000c17283b5003101360018761010e46cc3d34047800617e483b400585c60ba4002403f800600ac17280090d5500a600484a7257900963bb87791fd612f2001c029004a00ac00183a1007e0dec15783710386013c9984025804a00a633d80031e5e04d49774025808e000c00e806f004a01341838305060600a4024810f0a3e27bc8b594fb029e25043bd4029808e0094026830300060074005805300520142029c00b008e009402683030056000c00e82f3005e014600d834d0d3501360308002804b01bc14d8003003a011c15e802b001608c402e90e700c20bdc0128e4d009a0bccc468ed51f4e3f3c02882fc809b00bc02f40258016439c00e805905e600a400d81e3004a062c4088b132256441c2ed804d00a6098c02d40598016439c00e802f0036078c012818b10222c4c89591070bb601641318eeb2a6a3b62030c35303160d4202fce611dd20984a9f404d80160134a5c8fa880b754d47b44059801662e47138e5080a7002cc5c8e271cdd011e015800303ee00fa01ed16d186500be005802e806300c413d815a8063002cc3a402f80ce0a24c4440038006) (q (ReplayFast.packedGroup 1 0xc00580070bb200741da803d010e1e9c0da80450bde010c0268761004e0054217939302f2026430394a310e601e4b5d81d922562a1c39d808b002d) (ReplayFast.packedGroup 0 0x1580050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38783 : (runProg 6 (evenMask 217) (s38783,get4 s38783 0) p38783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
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
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h84 h86 h88 h90 h94 h100 h104 h106 h112
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s38783 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7619,(R u1 Z4 1)⟩,⟨(R u15 Z731 15),Z4740,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1894,Z5791,Z1894,Z1894⟩,⟨(R u49 Z2701 49),Z6820,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3644,Z7763,(R Z165 u36 36)⟩,⟨Z979,Z5003,Z979,Z979⟩,⟨Z2121,(R Z6082 u70 70),Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R Z6972 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3827,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1366,(R Z5260 u84 84),Z1366,Z1366⟩,⟨Z2318,(R Z6443 u118 118),Z2318,Z2318⟩,⟨Z3112,Z7102,Z3112,Z3112⟩⟩,⟨⟨Z587,(R Z4232 u84 84),Z587,Z587⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5601 u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2530 113),(R Z6683 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),Z7339,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,Z7648,(R u65 Z27 65)⟩,⟨(R u79 Z754 79),(R (R Z4803 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1930,Z5915,Z1930,Z1930⟩,⟨(R Z2778 u22 22),Z6852,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z211 1),Z3686,(R Z7796 u118 118),(R u1 Z211 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5063 u36 36) u84 84) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,Z6122,Z2146,Z2146⟩,⟨Z2990,(R Z7000 u70 70),Z2990,Z2990⟩⟩,⟨⟨Z466,Z3864,Z466,Z466⟩,⟨Z1396,(R (R Z5295 u84 84) u106 106),Z1396,Z1396⟩,⟨(R Z2347 u111 111),Z6534,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3128 63),Z7132,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z607,(R (R Z4396 u90 90) u106 106),Z607,Z607⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5667 u36 36) u100 100),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2546 49),(R Z6711 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7391,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,Z7674,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4865 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,Z5998,Z1989,Z1989⟩,⟨(R u127 Z2852 127),(R Z6876 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3730,Z7834,(R u15 Z305 15)⟩,⟨Z1236,(R (R Z5149 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2217,Z6242,Z2217,Z2217⟩,⟨(R u127 Z3045 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3980,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1412,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1412,Z1412⟩,⟨(R u112 Z2377 112),Z6579,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3194,Z7151,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z632 15),(R Z4486 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1733 u36 36),Z5724,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2609 49),Z6736,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3328,(R Z7449 u85 85),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z7740,(R u65 Z116 65)⟩,⟨(R Z938 u17 17),(R Z4928 u84 84),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6031 u70 70),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6898 u70 70),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z354,Z3769,Z7850,Z354⟩,⟨Z1287,(R (R Z5223 u84 84) u90 90),Z1287,Z1287⟩,⟨Z2246,(R Z6311 u85 85),Z2246,Z2246⟩,⟨Z3092,Z7060,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z550 79),Z4138,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1469 u30 30),(R (R (R Z5548 u36 36) u90 90) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z6622 u118 118),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨(R u63 Z3233 63),(R Z7294 u85 85),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4580 u36 36) u100 100),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1789 u36 36),(R (R (R Z5768 u36 36) u100 100) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2665,Z6776,Z2665,Z2665⟩,⟨Z3399,Z7591,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3463,Z7624,(R u1 Z11 1)⟩,⟨(R u15 Z737 15),(R Z4754 u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1901,(R Z5800 u106 106),Z1901,Z1901⟩,⟨(R u49 Z2713 49),Z6825,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3651,Z7767,(R Z189 u100 100)⟩,⟨(R u18 Z986 18),(R (R Z5013 u36 36) u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2133 u106 106),(R Z6090 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2966,(R Z6977 u70 70),Z2966,Z2966⟩⟩,⟨⟨Z429,Z3831,Z429,Z429⟩,⟨Z1375,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1375,Z1375⟩,⟨Z2328,Z6454,Z2328,Z2328⟩,⟨Z3116,Z7106,Z3116,Z3116⟩⟩,⟨⟨Z591,(R Z4316 u90 90),Z591,Z591⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5612 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6690,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7354,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,Z7654,(R u65 Z31 65)⟩,⟨(R u15 Z761 15),(R (R Z4828 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1934,(R Z5954 u70 70),Z1934,Z1934⟩,⟨(R u63 Z2814 63),Z6857,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3701,Z7807,(R (R Z244 u70 70) u85 85)⟩,⟨(R u88 Z1165 88),(R (R Z5092 u36 36) u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2150,Z6138,Z2150,Z2150⟩,⟨(R Z3013 u90 90),(R Z7006 u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨Z1400,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1400,Z1400⟩,⟨Z2355,Z6547,Z2355,Z2355⟩,⟨(R u127 Z3152 127),Z7136,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z611,Z4422,Z611,Z611⟩,⟨(R u88 Z1650 88),(R Z5673 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6719 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7397 u118 118),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,Z7679,(R u65 Z70 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z4875,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R Z2002 u40 40),Z6009,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2870,Z6880,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z318 15),Z3738,(R Z7838 u118 118),(R u15 Z318 15)⟩,⟨Z1247,(R (R Z5154 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2224,Z6263,Z2224,Z2224⟩,⟨(R u127 Z3056 127),(R (R Z7029 u70 70) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z512,(R (R Z4010 u36 36) u100 100),Z512,Z512⟩,⟨Z1426,(R Z5519 u90 90),Z1426,Z1426⟩,⟨(R u112 Z2388 112),Z6591,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3201 u30 30),(R Z7161 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4526 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1737,(R (R (R Z5754 u36 36) u100 100) u106 106),Z1737,Z1737⟩,⟨(R u113 Z2623 113),Z6742,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3353,(R Z7480 u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7745,(R u65 Z127 65)⟩,⟨Z960,(R Z4968 u90 90),Z960,Z960⟩,⟨Z2083,(R Z6050 u70 70),Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z6920 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3793,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u18 Z1296 18),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R Z2264 u36 36) u48 48),(R Z6335 u85 85),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨Z3096,Z7065,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4152 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1480 94),(R Z5558 u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2510 49),Z6654,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),(R Z7306 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4588 u36 36) u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1812 u100 100),(R (R (R Z5773 u36 36) u100 100) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2671 u36 36),(R Z6789 u85 85),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3417,(R Z7595 u118 118),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,Z7629,(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4765,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1913,Z5815,Z1913,Z1913⟩,⟨(R (R Z2750 u85 85) u118 118),Z6840,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3666,Z7775,(R (R Z193 u84 84) u100 100)⟩,⟨Z1038,(R (R Z5018 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2138,(R Z6098 u70 70),Z2138,Z2138⟩,⟨Z2978,(R Z6981 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1387,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1387,Z1387⟩,⟨Z2338,Z6477,Z2338,Z2338⟩,⟨Z3120,Z7112,Z3120,Z3120⟩⟩,⟨⟨Z599,(R Z4372 u90 90),Z599,Z599⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5618 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6697,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3268 63),(R Z7360 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,Z7659,(R u1 Z36 1)⟩,⟨(R u79 Z785 79),(R (R Z4849 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1944,Z5966,Z1944,Z1944⟩,⟨(R u127 Z2834 127),Z6862,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z262,Z3716,Z7811,Z262⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5108 u90 90) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2154,Z6151,Z2154,Z2154⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7011 u70 70),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z482,Z3879,Z482,Z482⟩,⟨Z1404,(R (R Z5464 u36 36) u100 100),Z1404,Z1404⟩,⟨Z2365,Z6558,Z2365,Z2365⟩,⟨(R u127 Z3163 127),Z7141,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z615,(R (R Z4432 u36 36) u100 100),Z615,Z615⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6726 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3320,(R Z7422 u85 85),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,(R Z7683 u118 118),(R u1 Z91 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z4910,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u104 Z2009 104),Z6014,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6885 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3745,(R Z7842 u118 118),(R u79 Z334 79)⟩,⟨(R Z1259 u17 17),Z5160,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2235,Z6279,Z2235,Z2235⟩,⟨(R u127 Z3063 127),(R Z7033 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4072,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5533 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2399 u106 106),Z6599,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u94 Z3210 94),(R Z7165 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4560 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1761 u100 100),(R (R Z5759 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2634 113),(R Z6746 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,Z7568,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z7755,Z139⟩,⟨(R Z965 u84 84),(R Z4976 u90 90),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2096,(R Z6062 u70 70),Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R (R Z6934 u70 70) u85 85),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3800,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1304,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1304,Z1304⟩,⟨(R u112 Z2274 112),Z6409,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3101,(R Z7070 u85 85),Z3101,Z3101⟩⟩,⟨⟨Z573,(R (R Z4199 u84 84) u90 90),Z573,Z573⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5567 u90 90) u106 106),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2518 49),Z6663,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3244 63),Z7327,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z710,(R Z4652 u106 106),Z710,Z710⟩,⟨Z1817,(R (R Z5778 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2684,Z6806,Z2684,Z2684⟩,⟨Z3433,Z7600,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,Z7643,(R u65 Z23 65)⟩,⟨(R u79 Z748 79),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1922,Z5823,Z1922,Z1922⟩,⟨Z2767,Z6845,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z200 1),Z3680,Z7790,(R u1 Z200 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5024,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2142,(R Z6111 u85 85),Z2142,Z2142⟩,⟨Z2984,(R Z6996 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),Z3858,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,(R Z5282 u84 84),Z1392,Z1392⟩,⟨(R Z2342 u111 111),(R Z6486 u118 118),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3124,(R Z7116 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z603,(R (R (R Z4384 u36 36) u90 90) u100 100),Z603,Z603⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5663 u36 36) u100 100),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2542 49),(R Z6703 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),Z7374,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,Z7664,(R u1 Z40 1)⟩,⟨(R u79 Z790 79),(R (R Z4860 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1955,Z5982,Z1955,Z1955⟩,⟨(R u127 Z2846 127),(R Z6872 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3722,(R Z7815 u118 118),(R Z272 u22 22)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5128 u36 36) u100 100),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2191,Z6159,Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R Z7015 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z486,Z3883,Z486,Z486⟩,⟨Z1408,(R (R Z5470 u36 36) u100 100),Z1408,Z1408⟩,⟨(R Z2369 u48 48),Z6566,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3175,Z7147,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z619 15),Z4458,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5715 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6730 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,(R Z7430 u85 85),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R Z7687 u118 118),(R u1 Z103 1)⟩,⟨Z924,(R (R Z4923 u84 84) u90 90),Z924,Z924⟩,⟨(R Z2029 u111 111),(R Z6023 u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6893 u70 70),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3756,(R Z7846 u118 118),(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),Z5186,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2240 u111 111),Z6291,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3085,(R Z7053 u85 85),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z539 79),Z4098,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1445 u84 84),(R (R (R Z5543 u36 36) u90 90) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6614,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨(R u94 Z3219 94),Z7169,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z671,(R (R Z4568 u36 36) u100 100),Z671,Z671⟩,⟨Z1782,(R (R Z5763 u36 36) u100 100),Z1782,Z1782⟩,⟨Z2647,Z6769,Z2647,Z2647⟩,⟨Z3393,(R Z7576 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z158,Z3637,Z7759,Z158⟩,⟨(R u18 Z972 18),(R Z4984 u106 106),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2105,(R Z6070 u70 70),Z2105,Z2105⟩,⟨(R u113 Z2946 113),(R Z6967 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3816,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1343,Z1343⟩,⟨(R (R Z2292 u100 100) u106 106),Z6430,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3108,Z7097,Z3108,Z3108⟩⟩,⟨⟨Z582,(R (R (R Z4214 u36 36) u84 84) u100 100),Z582,Z582⟩,⟨(R u94 Z1536 94),(R (R Z5588 u36 36) u100 100),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2526 113),Z6675,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z7333,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4688,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1875,(R (R Z5786 u36 36) u100 100),Z1875,Z1875⟩,⟨(R (R Z2697 u84 84) u100 100),Z6813,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3439,Z7607,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7620,(R u1 Z5 1)⟩,⟨(R u15 Z732 15),(R (R Z4741 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1896,(R Z5796 u106 106),Z1896,Z1896⟩,⟨(R u49 Z2705 49),Z6821,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3645,(R Z7764 u118 118),(R Z167 u36 36)⟩,⟨Z980,(R Z5005 u106 106),Z980,Z980⟩,⟨Z2128,(R Z6083 u70 70),Z2128,Z2128⟩,⟨(R u113 Z2956 113),(R Z6973 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3828,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1369,(R (R Z5261 u84 84) u106 106),Z1369,Z1369⟩,⟨Z2319,Z6445,Z2319,Z2319⟩,⟨Z3113,Z7103,Z3113,Z3113⟩⟩,⟨⟨Z588,(R Z4246 u84 84),Z588,Z588⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5606,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2531 113),Z6685,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),Z7340,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,Z7649,(R u65 Z28 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R (R (R Z4816 u36 36) u90 90) u100 100),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1931,Z5935,Z1931,Z1931⟩,⟨Z2806,Z6853,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),Z3688,Z7804,(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),(R Z5064 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2147,Z6130,Z2147,Z2147⟩,⟨Z2992,(R Z7001 u70 70),Z2992,Z2992⟩⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨Z1397,(R (R Z5296 u84 84) u106 106),Z1397,Z1397⟩,⟨Z2348,Z6535,Z2348,Z2348⟩,⟨(R u63 Z3137 63),Z7133,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z608,(R Z4398 u90 90),Z608,Z608⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5669 u36 36) u100 100),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2547 49),(R Z6713 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3297 127),Z7392,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3559,Z7675,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4866 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1990,Z5999,Z1990,Z1990⟩,⟨Z2855,Z6877,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),Z3732,(R Z7835 u118 118),(R u15 Z308 15)⟩,⟨Z1239,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1239,Z1239⟩,⟨Z2218,Z6246,Z2218,Z2218⟩,⟨(R u127 Z3049 127),(R Z7026 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z3982 u84 84),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1413,(R Z5512 u90 90),Z1413,Z1413⟩,⟨(R u112 Z2378 112),Z6583,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3198,Z7158,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4514 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1734 u36 36),(R Z5736 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2610 49),Z6738,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3345,(R Z7450 u85 85),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z7742,(R u65 Z117 65)⟩,⟨(R Z939 u17 17),(R (R Z4930 u84 84) u106 106),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z6038 u70 70),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨Z2912,(R (R Z6899 u70 70) u118 118),Z2912,Z2912⟩⟩,⟨⟨Z364,Z3771,(R Z7851 u118 118),Z364⟩,⟨(R u18 Z1290 18),(R (R Z5224 u84 84) u90 90),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2252,(R Z6314 u85 85),Z2252,Z2252⟩,⟨Z3093,Z7062,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z551 79),Z4142,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1470 u30 30),(R (R (R Z5549 u36 36) u90 90) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6623 u118 118),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨(R u63 Z3234 63),(R Z7295 u85 85),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4582 u36 36) u100 100),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1791,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1791,Z1791⟩,⟨(R Z2668 u36 36),(R Z6777 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3403,Z7592,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3464,Z7626,(R u1 Z12 1)⟩,⟨(R u15 Z739 15),Z4757,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1906,(R Z5801 u106 106),Z1906,Z1906⟩,⟨(R u49 Z2719 49),Z6826,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3661,(R Z7768 u118 118),(R (R Z190 u84 84) u100 100)⟩,⟨Z990,(R (R (R Z5014 u36 36) u100 100) u106 106),Z990,Z990⟩,⟨(R Z2134 u106 106),(R Z6091 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2968,(R Z6978 u70 70),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z434 65),Z3832,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1376,Z1376⟩,⟨Z2329,Z6455,Z2329,Z2329⟩,⟨Z3117,Z7108,Z3117,Z3117⟩⟩,⟨⟨Z593,(R (R Z4330 u36 36) u100 100),Z593,Z593⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5614 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z6691,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,Z7356,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3514,Z7655,(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R Z4831 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1941,(R Z5955 u70 70),Z1941,Z1941⟩,⟨(R u63 Z2815 63),Z6858,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,Z3703,Z7808,Z249⟩,⟨Z1174,(R Z5102 u90 90),Z1174,Z1174⟩,⟨Z2151,Z6139,Z2151,Z2151⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7007 u70 70) u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z479,Z3875,Z479,Z479⟩,⟨Z1401,(R Z5423 u90 90),Z1401,Z1401⟩,⟨Z2356,Z6551,Z2356,Z2356⟩,⟨(R u127 Z3153 127),Z7137,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z612,Z4426,Z612,Z612⟩,⟨Z1659,(R Z5688 u106 106),Z1659,Z1659⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6721 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3317,(R Z7411 u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3572,(R Z7680 u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z4878,(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R u104 Z2004 104),Z6010,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2881 u24 24),(R Z6881 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3739,Z7839,(R u15 Z320 15)⟩,⟨Z1254,(R (R Z5155 u36 36) u100 100),Z1254,Z1254⟩,⟨Z2229,Z6270,Z2229,Z2229⟩,⟨(R u127 Z3057 127),(R Z7030 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4012 u36 36) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1427,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1427,Z1427⟩,⟨(R u112 Z2389 112),(R Z6594 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R Z3202 u30 30),Z7162,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4554 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1757,(R (R Z5755 u36 36) u100 100),Z1757,Z1757⟩,⟨(R u113 Z2624 113),Z6743,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3357,(R Z7483 u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R Z7746 u118 118),(R u65 Z128 65)⟩,⟨Z961,(R (R (R Z4969 u36 36) u90 90) u100 100),Z961,Z961⟩,⟨Z2084,(R Z6051 u70 70),Z2084,Z2084⟩,⟨(R u49 Z2926 49),(R Z6922 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3794,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1297 18),(R (R Z5229 u84 84) u90 90),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2266 u36 36),(R Z6338 u85 85),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3097,(R Z7066 u118 118),Z3097,Z3097⟩⟩,⟨⟨Z562,(R Z4162 u106 106),Z562,Z562⟩,⟨(R u94 Z1483 94),(R (R Z5559 u90 90) u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2511 49),Z6655,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),Z7320,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z704,(R Z4596 u106 106),Z704,Z704⟩,⟨(R Z1813 u100 100),(R (R Z5774 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2672 u36 36),(R Z6790 u85 85),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3418,Z7596,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7630 u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),(R (R Z4770 u84 84) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1918,Z5816,Z1918,Z1918⟩,⟨Z2755,Z6842,Z2755,Z2755⟩⟩,⟨⟨Z194,Z3668,Z7782,Z194⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5019 u36 36) u100 100),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2139,(R Z6099 u70 70),Z2139,Z2139⟩,⟨Z2979,(R Z6992 u70 70),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1388,Z1388⟩,⟨Z2339,Z6478,Z2339,Z2339⟩,⟨Z3121,Z7113,Z3121,Z3121⟩⟩,⟨⟨Z600,(R Z4374 u90 90),Z600,Z600⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5623,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2539 113),Z6698,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3269 63),Z7361,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,Z7661,(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4850,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1948 u40 40),(R Z5970 u85 85),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2837 127),Z6869,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3718,Z7812,(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5112 u90 90),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2155,Z6154,Z2155,Z2155⟩,⟨Z3018,(R Z7012 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z483,Z3880,Z483,Z483⟩,⟨Z1405,(R (R Z5465 u36 36) u100 100),Z1405,Z1405⟩,⟨Z2366,Z6559,Z2366,Z2366⟩,⟨(R u127 Z3164 127),Z7142,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z616,Z4436,Z616,Z616⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5711 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6727 u70 70),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3321,(R Z7424 u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,Z7684,(R u1 Z92 1)⟩,⟨Z917,(R (R Z4911 u36 36) u100 100),Z917,Z917⟩,⟨(R u104 Z2010 104),Z6015,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6888 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3746,Z7843,(R u79 Z340 79)⟩,⟨(R Z1260 u17 17),Z5166,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2236 u111 111),Z6282,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3068,(R (R Z7034 u70 70) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z525 15),Z4080,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5535 u90 90) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6606,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3213 94),Z7166,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5760 u36 36) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2635 113),Z6747,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,Z7573,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z7756,Z141⟩,⟨(R Z966 u84 84),(R Z4977 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2099,(R Z6063 u70 70),Z2099,Z2099⟩,⟨Z2935,(R (R Z6943 u70 70) u85 85),Z2935,Z2935⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3810,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u18 Z1308 18),(R Z5238 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u112 Z2275 112),Z6410,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3105,(R Z7079 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z579,(R (R Z4200 u84 84) u90 90),Z579,Z579⟩,⟨(R u94 Z1529 94),(R (R Z5569 u90 90) u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2521 49),(R Z6666 u118 118),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3247 63),Z7329,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4668 u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1871,(R (R Z5780 u36 36) u100 100),Z1871,Z1871⟩,⟨(R Z2694 u100 100),Z6808,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3434,Z7601,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,Z7644,(R u65 Z24 65)⟩,⟨(R u79 Z749 79),(R Z4775 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,Z5827,Z1923,Z1923⟩,⟨Z2774,(R Z6846 u118 118),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z201 1),Z3682,(R Z7792 u118 118),(R u1 Z201 1)⟩,⟨Z1129,Z5027,Z1129,Z1129⟩,⟨Z2143,Z6117,Z2143,Z2143⟩,⟨Z2986,(R Z6997 u70 70),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z452 65),Z3860,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R Z5283 u84 84),Z1393,Z1393⟩,⟨(R Z2343 u111 111),Z6489,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3125 63),Z7117,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z604,(R Z4388 u90 90),Z604,Z604⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5664 u36 36) u100 100),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2543 49),Z6706,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),Z7385,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3542,(R Z7665 u118 118),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u112 (R u79 Z791 79) 112),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u104 Z1961 104),Z5990,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u127 Z2847 127),Z6873,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z273 u22 22),Z3725,Z7816,(R Z273 u22 22)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5138 u36 36) u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2212,(R Z6162 u118 118),Z2212,Z2212⟩,⟨(R u63 Z3025 63),(R Z7022 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z496,Z3885,Z496,Z496⟩,⟨Z1409,(R (R Z5472 u36 36) u100 100),Z1409,Z1409⟩,⟨(R Z2370 u48 48),Z6567,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3177,Z7148,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),Z4466,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5716 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6732,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,(R Z7431 u85 85),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7733,(R u1 Z104 1)⟩,⟨Z934,(R Z4924 u84 84),Z934,Z934⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6026,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u104 Z2902 104),(R Z6895 u70 70),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3763,Z7847,(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),(R (R (R Z5212 u36 36) u84 84) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2241 u111 111),(R Z6298 u85 85),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3086,Z7055,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z543 79),Z4100,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u112 (R u104 Z2494 104) 112),Z6615,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨(R u94 Z3222 94),(R Z7170 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z676,(R (R Z4572 u36 36) u100 100),Z676,Z676⟩,⟨(R Z1786 u36 36),(R (R Z5765 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2652,Z6773,Z2652,Z2652⟩,⟨Z3394,Z7577,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z162,Z3639,Z7760,Z162⟩,⟨(R u18 Z973 18),Z4989,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2107,(R Z6071 u70 70),Z2107,Z2107⟩,⟨(R u113 Z2947 113),(R Z6968 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3817,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1362,(R (R Z5251 u84 84) u106 106),Z1362,Z1362⟩,⟨Z2295,Z6434,Z2295,Z2295⟩,⟨Z3109,Z7098,Z3109,Z3109⟩⟩,⟨⟨Z583,(R (R (R Z4215 u36 36) u84 84) u100 100),Z583,Z583⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5589,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2527 113),Z6678,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),Z7335,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4732,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,(R (R Z5787 u36 36) u100 100),Z1886,Z1886⟩,⟨(R (R Z2698 u84 84) u100 100),Z6814,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3451,Z7609,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z7622,(R u1 Z8 1)⟩,⟨(R u15 Z734 15),Z4742,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1897,(R Z5797 u106 106),Z1897,Z1897⟩,⟨(R u49 Z2706 49),Z6823,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z172,Z3647,Z7765,Z172⟩,⟨(R u18 Z984 18),Z5010,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z2130 u106 106),(R Z6086 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),(R Z6974 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3829,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1370,(R Z5266 u84 84),Z1370,Z1370⟩,⟨Z2326,Z6447,Z2326,Z2326⟩,⟨Z3114,Z7104,Z3114,Z3114⟩⟩,⟨⟨Z589,(R Z4248 u84 84),Z589,Z589⟩,⟨Z1553,(R (R Z5608 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u113 Z2532 113),Z6686,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),(R Z7341 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,(R Z7650 u118 118),(R u65 Z29 65)⟩,⟨(R u15 Z759 15),(R Z4817 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1932,Z5943,Z1932,Z1932⟩,⟨(R u63 Z2808 63),(R Z6854 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3697,Z7805,(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),(R Z5065 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2148,Z6131,Z2148,Z2148⟩,⟨Z3002,(R Z7003 u70 70),Z3002,Z3002⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨Z1398,(R (R Z5297 u84 84) u106 106),Z1398,Z1398⟩,⟨Z2353,Z6539,Z2353,Z2353⟩,⟨(R u63 Z3140 63),Z7134,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z609,(R Z4418 u90 90),Z609,Z609⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5670 u36 36) u100 100),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6715 u70 70),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7395 u118 118),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3560,Z7677,(R u65 Z63 65)⟩,⟨(R u18 Z878 18),(R (R Z4867 u36 36) u100 100),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R Z1999 u40 40),Z6006,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2859,Z6878,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),Z3733,Z7836,(R u15 Z309 15)⟩,⟨Z1241,(R (R Z5151 u36 36) u100 100),Z1241,Z1241⟩,⟨Z2219,Z6254,Z2219,Z2219⟩,⟨(R u127 Z3050 127),(R Z7027 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z3994 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1414,(R (R Z5514 u90 90) u106 106),Z1414,Z1414⟩,⟨Z2382,Z6587,Z2382,Z2382⟩,⟨(R Z3199 u30 30),Z7159,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4515 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1735 u36 36),Z5752,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2621 113),Z6739,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3351,(R (R Z7451 u85 85) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,Z7743,(R u65 Z118 65)⟩,⟨(R Z940 u17 17),(R (R Z4956 u36 36) u100 100),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6039 u70 70),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u49 Z2914 49),(R Z6900 u70 70),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3773,(R Z7852 u118 118),(R Z374 u24 24)⟩,⟨Z1291,(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),Z1291,Z1291⟩,⟨Z2258,(R Z6318 u85 85),Z2258,Z2258⟩,⟨Z3094,Z7063,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z555 79),Z4146,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1471 u30 30),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6626,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u63 Z3235 63),(R Z7297 u85 85),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4584 u36 36) u100 100),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1808,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1808,Z1808⟩,⟨Z2669,Z6778,Z2669,Z2669⟩,⟨Z3412,Z7593,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,Z7627,(R u1 Z16 1)⟩,⟨(R u15 Z741 15),(R (R Z4758 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,Z5805,Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R Z6827 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3663,Z7770,(R (R Z191 u84 84) u100 100)⟩,⟨(R Z995 u24 24),(R (R Z5015 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2135,(R (R Z6094 u70 70) u118 118),Z2135,Z2135⟩,⟨Z2969,(R Z6979 u70 70),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z437 65),Z3841,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1381,Z1381⟩,⟨Z2330,Z6473,Z2330,Z2330⟩,⟨Z3118,Z7109,Z3118,Z3118⟩⟩,⟨⟨Z594,(R Z4370 u90 90),Z594,Z594⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5615 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6694 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),Z7357,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,Z7657,(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R (R Z4839 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1942,Z5958,Z1942,Z1942⟩,⟨(R u63 Z2820 63),Z6860,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z258,Z3704,Z7809,Z258⟩,⟨(R Z1181 u85 85),(R Z5104 u90 90),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2152,Z6147,Z2152,Z2152⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7008 u70 70),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z480,Z3876,Z480,Z480⟩,⟨Z1402,(R (R Z5424 u90 90) u106 106),Z1402,Z1402⟩,⟨Z2357,Z6554,Z2357,Z2357⟩,⟨(R u127 Z3154 127),Z7139,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z613,Z4428,Z613,Z613⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5708 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6722 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,(R Z7413 u85 85),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z7681,Z88⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4883 u106 106),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u104 Z2006 104),Z6011,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6882,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3741,(R Z7840 u118 118),(R u79 Z328 79)⟩,⟨(R Z1256 u17 17),(R (R Z5156 u36 36) u100 100),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2230,Z6274,Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R Z7031 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4056 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1430,(R (R Z5525 u90 90) u106 106),Z1430,Z1430⟩,⟨(R u112 Z2390 112),(R Z6595 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3203 u30 30),Z7163,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4556 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5756 u36 36) u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2632 113),Z6744,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3359,(R (R Z7486 u85 85) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,Z7747,(R u65 Z129 65)⟩,⟨Z963,(R Z4970 u90 90),Z963,Z963⟩,⟨Z2086,(R Z6054 u70 70),Z2086,Z2086⟩,⟨(R u49 Z2927 49),(R Z6929 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3797,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u18 Z1302 18),(R (R Z5234 u84 84) u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z6346 u85 85),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3099,Z7067,Z3099,Z3099⟩⟩,⟨⟨Z565,Z4168,Z565,Z565⟩,⟨Z1492,(R Z5561 u90 90),Z1492,Z1492⟩,⟨(R u49 Z2514 49),Z6659,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),Z7322,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4600,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1814 u100 100),(R (R Z5776 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2673 u36 36),(R (R Z6791 u85 85) u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3420,Z7597,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,Z7631,(R u65 Z21 65)⟩,⟨(R u79 Z745 79),(R Z4771 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1919,(R Z5817 u106 106),Z1919,Z1919⟩,⟨Z2756,Z6843,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z195 1),Z3670,Z7783,(R u1 Z195 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5020 u36 36) u100 100),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2140,Z6106,Z2140,Z2140⟩,⟨Z2981,(R Z6993 u70 70),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z447 65),Z3849,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1389,Z1389⟩,⟨Z2340,Z6479,Z2340,Z2340⟩,⟨Z3122,Z7114,Z3122,Z3122⟩⟩,⟨⟨Z601,(R Z4378 u90 90),Z601,Z601⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5636 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),Z6699,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R Z7368 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3536,Z7662,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4852 u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u104 Z1951 104),Z5978,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u127 Z2840 127),Z6870,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3719,(R Z7813 u118 118),(R Z270 u22 22)⟩,⟨(R u88 Z1217 88),(R Z5114 u90 90),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2156,Z6155,Z2156,Z2156⟩,⟨(R u63 Z3019 63),(R Z7013 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,⟨Z1406,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1406,Z1406⟩,⟨Z2367,(R Z6562 u118 118),Z2367,Z2367⟩,⟨(R u127 Z3165 127),Z7144,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z617,(R Z4442 u106 106),Z617,Z617⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5712 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R Z6728 u70 70),Z2594,Z2594⟩,⟨Z3322,(R Z7426 u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R Z7685 u118 118),(R u1 Z101 1)⟩,⟨Z922,Z4912,Z922,Z922⟩,⟨(R u104 Z2013 104),Z6018,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2891 104),(R Z6889 u70 70),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3747,(R Z7844 u118 118),(R u79 Z341 79)⟩,⟨(R Z1261 u17 17),Z5167,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2237 u111 111),(R Z6286 u118 118),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3071,(R Z7035 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4082 u36 36) u100 100),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1443 u90 90),(R Z5540 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6607,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,Z7167,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4563 u36 36) u100 100) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1763 u106 106),(R (R (R Z5761 u36 36) u100 100) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2636 113),(R Z6764 u85 85),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,Z7574,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3633,(R Z7757 u118 118),Z146⟩,⟨(R Z967 u84 84),Z4980,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2102,(R Z6066 u70 70),Z2102,Z2102⟩,⟨(R u113 Z2940 113),(R Z6959 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3813,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1311 u30 30),(R (R Z5240 u84 84) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2278,Z6411,Z2278,Z2278⟩,⟨Z3106,(R Z7081 u85 85),Z3106,Z3106⟩⟩,⟨⟨Z580,(R Z4204 u84 84),Z580,Z580⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5571 u90 90) u106 106),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6667 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3248 127),(R Z7330 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4672 u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1873,(R (R Z5781 u36 36) u100 100),Z1873,Z1873⟩,⟨(R Z2695 u84 84),Z6810,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3436,Z7604,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,Z7646,(R u65 Z25 65)⟩,⟨(R u79 Z751 79),(R (R Z4777 u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1924,Z5872,Z1924,Z1924⟩,⟨(R Z2775 u22 22),Z6847,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3683,Z7793,(R u1 Z206 1)⟩,⟨Z1141,(R Z5039 u106 106),Z1141,Z1141⟩,⟨Z2144,Z6119,Z2144,Z2144⟩,⟨Z2987,(R Z6998 u70 70),Z2987,Z2987⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1394,(R Z5284 u84 84),Z1394,Z1394⟩,⟨(R Z2344 u111 111),Z6490,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3126 63),Z7129,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z605,(R Z4390 u90 90),Z605,Z605⟩,⟨(R Z1629 u30 30),(R (R (R Z5665 u36 36) u100 100) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2544 49),Z6707,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7387,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,Z7666,(R u1 Z42 1)⟩,⟨(R u112 (R u79 Z793 79) 112),(R (R Z4862 u36 36) u100 100),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5991,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z2849 127),Z6874,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z3726,(R Z7817 u118 118),Z300⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5141 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2214,(R Z6163 u118 118),Z2214,Z2214⟩,⟨(R u63 Z3030 63),(R Z7023 u70 70),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z506 u90 90),Z3886,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1410,(R Z5509 u90 90),Z1410,Z1410⟩,⟨(R Z2372 u48 48),Z6570,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3182,Z7149,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z622 15),Z4470,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1712,Z5722,Z1712,Z1712⟩,⟨(R u49 Z2606 49),(R Z6733 u85 85),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3326,(R (R Z7432 u85 85) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z113,Z3593,Z7736,Z113⟩,⟨Z935,(R Z4926 u84 84),Z935,Z935⟩,⟨(R u104 Z2059 104),Z6027,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u88 Z2903 88),(R Z6896 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z349,Z3765,(R Z7848 u118 118),Z349⟩,⟨(R Z1285 u90 90),(R Z5214 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2242,(R Z6302 u85 85),Z2242,Z2242⟩,⟨Z3087,Z7056,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z544 79),Z4116,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1447,Z1447⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6618,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R Z3224 u118 118),Z7171,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z682,(R (R Z4578 u36 36) u100 100),Z682,Z682⟩,⟨(R Z1787 u36 36),(R (R Z5766 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2654,Z6774,Z2654,Z2654⟩,⟨Z3395,Z7588,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3641,(R Z7761 u118 118),(R Z163 u36 36)⟩,⟨(R u18 Z974 18),(R (R Z4992 u36 36) u100 100),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2108,(R Z6078 u70 70),Z2108,Z2108⟩,⟨(R u113 Z2952 113),(R (R Z6969 u70 70) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3823,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1363,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1363,Z1363⟩,⟨Z2300,Z6438,Z2300,Z2300⟩,⟨Z3110,Z7099,Z3110,Z3110⟩⟩,⟨⟨Z585,(R (R (R Z4216 u36 36) u84 84) u100 100),Z585,Z585⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z5598 u36 36) u100 100),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2528 113),Z6679,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),Z7337,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4733,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1892,(R (R Z5788 u36 36) u100 100),Z1892,Z1892⟩,⟨(R (R Z2699 u84 84) u100 100),Z6817,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3452,Z7611,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3462,Z7623,(R u1 Z9 1)⟩,⟨(R u15 Z735 15),(R Z4744 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1899,(R Z5799 u106 106),Z1899,Z1899⟩,⟨(R u49 Z2707 49),Z6824,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3649,(R Z7766 u118 118),(R Z188 u84 84)⟩,⟨(R u18 Z985 18),(R (R Z5012 u36 36) u100 100),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2131 u106 106),(R Z6087 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,(R Z6976 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z3830,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1371,Z1371⟩,⟨Z2327,Z6453,Z2327,Z2327⟩,⟨Z3115,(R Z7105 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z590,(R Z4250 u84 84),Z590,Z590⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z6687,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),Z7342,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3510,Z7651,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R (R Z4819 u90 90) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1933,Z5951,Z1933,Z1933⟩,⟨(R u63 Z2811 63),Z6855,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3699,(R Z7806 u118 118),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R (R Z5066 u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2149,Z6135,Z2149,Z2149⟩,⟨(R Z3012 u106 106),(R Z7005 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z475,Z3873,Z475,Z475⟩,⟨Z1399,(R Z5418 u90 90),Z1399,Z1399⟩,⟨Z2354,Z6546,Z2354,Z2354⟩,⟨(R u127 Z3151 127),(R Z7135 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z610,(R Z4420 u90 90),Z610,Z610⟩,⟨(R u88 Z1649 88),(R (R Z5671 u36 36) u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2549 49),(R Z6718 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3299 127),Z7396,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,Z7678,(R u65 Z65 65)⟩,⟨(R u18 Z879 18),Z4870,(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R Z2001 u40 40),Z6007,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2860,(R Z6879 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z315 15),Z3735,Z7837,(R u15 Z315 15)⟩,⟨Z1242,(R (R Z5152 u36 36) u100 100),Z1242,Z1242⟩,⟨Z2223,Z6255,Z2223,Z2223⟩,⟨(R u127 Z3051 127),(R Z7028 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3998,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1420,(R Z5518 u90 90),Z1420,Z1420⟩,⟨Z2384,Z6590,Z2384,Z2384⟩,⟨(R Z3200 u30 30),Z7160,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4516 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1736 u36 36),(R (R Z5753 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2622 113),Z6740,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,(R Z7476 u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z7744,(R u65 Z126 65)⟩,⟨(R Z941 u17 17),(R Z4966 u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R Z6042 u70 70) u85 85),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u49 Z2920 49),(R Z6919 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3774,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1292,(R (R Z5226 u84 84) u90 90),Z1292,Z1292⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6330 u85 85),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3095,Z7064,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4150 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1479 94),(R (R Z5552 u90 90) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2509 49),Z6627,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),(R Z7304 u85 85),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4587 u36 36) u100 100),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1809,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1809,Z1809⟩,⟨(R Z2670 u36 36),(R Z6781 u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3413,Z7594,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3467,(R Z7628 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z742 79),(R Z4761 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,Z5806,Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6828,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3665,Z7772,(R (R Z192 u84 84) u100 100)⟩,⟨Z1037,(R (R Z5016 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2137,(R (R Z6095 u70 70) u118 118),Z2137,Z2137⟩,⟨Z2977,(R (R Z6980 u70 70) u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1382,Z1382⟩,⟨Z2331,Z6474,Z2331,Z2331⟩,⟨Z3119,Z7110,Z3119,Z3119⟩⟩,⟨⟨Z595,(R Z4371 u90 90),Z595,Z595⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5616 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6695 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),Z7359,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3519,(R Z7658 u118 118),Z35⟩,⟨(R u15 Z766 15),(R Z4842 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1943,Z5959,Z1943,Z1943⟩,⟨(R u63 Z2826 63),(R Z6861 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z260,Z3706,(R Z7810 u118 118),Z260⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2153,Z6150,Z2153,Z2153⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7010 u70 70),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z481,Z3878,Z481,Z481⟩,⟨Z1403,(R (R Z5454 u36 36) u100 100),Z1403,Z1403⟩,⟨Z2358,Z6555,Z2358,Z2358⟩,⟨(R u127 Z3162 127),Z7140,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z614,(R (R Z4430 u36 36) u100 100),Z614,Z614⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5709 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6723 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3319,(R Z7420 u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,Z7682,(R u1 Z90 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4886 u106 106),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u104 Z2007 104),Z6013,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6883 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3742,Z7841,(R u79 Z331 79)⟩,⟨(R Z1257 u17 17),Z5159,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2231,Z6278,Z2231,Z2231⟩,⟨(R u127 Z3062 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4068 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1439,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1439,Z1439⟩,⟨Z2394,Z6598,Z2394,Z2394⟩,⟨Z3209,Z7164,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4558 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5758 u36 36) u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2633 113),Z6745,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,(R Z7487 u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z7754,(R u65 Z130 65)⟩,⟨(R Z964 u84 84),(R (R Z4972 u90 90) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2087,(R Z6055 u70 70),Z2087,Z2087⟩,⟨(R u49 Z2930 49),(R Z6931 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3799,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u18 Z1303 18),(R Z5236 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z2268 u36 36) u48 48),Z6402,(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨Z3100,(R Z7069 u85 85),Z3100,Z3100⟩⟩,⟨⟨Z567,(R (R Z4198 u84 84) u90 90),Z567,Z567⟩,⟨(R Z1499 u85 85),(R (R Z5566 u90 90) u106 106),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2515 49),Z6662,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),Z7326,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4604,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1815 u100 100),(R (R Z5777 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2678,(R Z6792 u85 85),Z2678,Z2678⟩,⟨Z3432,Z7599,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R Z7632 u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R Z4773 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1920,(R Z5818 u106 106),Z1920,Z1920⟩,⟨Z2764,Z6844,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z199 1),Z3672,Z7786,(R u1 Z199 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5022 u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2141,Z6107,Z2141,Z2141⟩,⟨Z2982,(R Z6995 u70 70),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z449 65),Z3854,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R Z5279 u84 84),Z1390,Z1390⟩,⟨Z2341,Z6482,Z2341,Z2341⟩,⟨Z3123,Z7115,Z3123,Z3123⟩⟩,⟨⟨Z602,(R (R (R Z4382 u36 36) u90 90) u100 100),Z602,Z602⟩,⟨Z1606,(R (R Z5653 u36 36) u100 100),Z1606,Z1606⟩,⟨Z2541,(R Z6702 u118 118),Z2541,Z2541⟩,⟨(R u63 Z3273 63),Z7371,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3538,Z7663,(R u1 Z39 1)⟩,⟨(R u79 Z789 79),(R (R Z4859 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z1952 104),Z5981,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u127 Z2841 127),Z6871,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z271 u22 22),Z3721,Z7814,(R Z271 u22 22)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5117 u36 36) u100 100),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2189,Z6158,Z2189,Z2189⟩,⟨(R u63 Z3023 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z485,Z3882,Z485,Z485⟩,⟨Z1407,(R (R Z5467 u36 36) u100 100),Z1407,Z1407⟩,⟨Z2368,(R Z6563 u118 118),Z2368,Z2368⟩,⟨(R u127 Z3166 127),Z7146,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4452,Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5714 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,(R Z7429 u85 85),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3582,Z7686,(R u1 Z102 1)⟩,⟨Z923,Z4918,Z923,Z923⟩,⟨Z2015,(R Z6022 u118 118),Z2015,Z2015⟩,⟨(R u88 Z2892 88),(R Z6891 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3749,Z7845,(R u79 Z343 79)⟩,⟨Z1274,(R Z5175 u106 106),Z1274,Z1274⟩,⟨(R Z2238 u111 111),Z6290,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3079,(R (R Z7036 u70 70) u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4084 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5542 u36 36) u90 90) u100 100),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6611,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3216 94),(R Z7168 u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z669,(R (R (R Z4564 u36 36) u100 100) u106 106),Z669,Z669⟩,⟨Z1765,(R (R Z5762 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2645,Z6767,Z2645,Z2645⟩,⟨Z3392,Z7575,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z152,Z3635,Z7758,Z152⟩,⟨Z969,(R (R Z4981 u36 36) u100 100),Z969,Z969⟩,⟨Z2104,(R Z6067 u70 70),Z2104,Z2104⟩,⟨(R u113 Z2943 113),(R Z6961 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z3814,Z406,Z406⟩,⟨Z1341,(R Z5245 u84 84),Z1341,Z1341⟩,⟨(R u112 Z2287 112),Z6414,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3107,Z7095,Z3107,Z3107⟩⟩,⟨⟨Z581,(R Z4210 u84 84),Z581,Z581⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5578 u90 90),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2525 113),Z6674,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),Z7331,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4676,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1874,(R (R Z5782 u36 36) u100 100),Z1874,Z1874⟩,⟨(R (R Z2696 u84 84) u100 100),Z6812,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3437,Z7606,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,Z7647,(R u65 Z26 65)⟩,⟨(R u79 Z752 79),(R Z4782 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1929,(R Z5879 u70 70),Z1929,Z1929⟩,⟨(R Z2776 u22 22),Z6851,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z207 1),Z3684,Z7795,(R u1 Z207 1)⟩,⟨Z1142,(R (R Z5059 u84 84) u90 90),Z1142,Z1142⟩,⟨Z2145,Z6121,Z2145,Z2145⟩,⟨Z2989,(R (R Z6999 u70 70) u118 118),Z2989,Z2989⟩⟩,⟨⟨Z465,Z3863,Z465,Z465⟩,⟨Z1395,(R (R Z5292 u84 84) u106 106),Z1395,Z1395⟩,⟨(R Z2345 u111 111),Z6491,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3127 63),Z7131,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z606,(R (R Z4394 u90 90) u106 106),Z606,Z606⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5666 u36 36) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6710 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3295 127),Z7389,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3555,Z7673,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R Z4863 u36 36) u100 100),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1977,Z5994,Z1977,Z1977⟩,⟨(R u127 Z2850 127),Z6875,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3729,Z7833,(R u15 Z302 15)⟩,⟨Z1235,(R (R Z5148 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2215,(R Z6234 u85 85),Z2215,Z2215⟩,⟨(R u63 Z3037 63),(R Z7024 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z507 u106 106),Z3976,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1411,(R Z5510 u90 90),Z1411,Z1411⟩,⟨(R u112 Z2376 112),Z6571,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3188,(R Z7150 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4476 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1729,Z5723,Z1729,Z1729⟩,⟨(R u49 Z2607 49),Z6735,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3327,(R Z7433 u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R Z7739 u118 118),(R u65 Z115 65)⟩,⟨Z936,(R (R (R Z4927 u36 36) u84 84) u100 100),Z936,Z936⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z6030 u70 70),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6897 u70 70),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z353,Z3767,(R Z7849 u118 118),Z353⟩,⟨(R Z1286 u90 90),(R (R Z5222 u84 84) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2245,(R Z6310 u85 85),Z2245,Z2245⟩,⟨Z3091,Z7058,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z545 79),(R Z4134 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1465,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1465,Z1465⟩,⟨(R u112 Z2496 112),Z6619,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u63 Z3232 63),(R Z7172 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z689,(R (R Z4579 u36 36) u100 100),Z689,Z689⟩,⟨(R Z1788 u36 36),(R (R Z5767 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2660,Z6775,Z2660,Z2660⟩,⟨Z3397,Z7589,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3642,Z7762,(R Z164 u36 36)⟩,⟨Z978,(R (R Z5002 u36 36) u100 100),Z978,Z978⟩,⟨Z2109,(R Z6079 u70 70),Z2109,Z2109⟩,⟨(R u113 Z2953 113),(R Z6970 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3826,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1364,(R Z5259 u84 84),Z1364,Z1364⟩,⟨Z2314,(R Z6442 u118 118),Z2314,Z2314⟩,⟨Z3111,Z7101,Z3111,Z3111⟩⟩,⟨⟨Z586,(R Z4230 u84 84),Z586,Z586⟩,⟨(R u94 Z1542 94),Z5599,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2529 113),(R Z6682 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),Z7338,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4737 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1893,(R Z5789 u106 106),Z1893,Z1893⟩,⟨Z2700,Z6819,Z2700,Z2700⟩,⟨Z3455,Z7618,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38783 ok38783)
